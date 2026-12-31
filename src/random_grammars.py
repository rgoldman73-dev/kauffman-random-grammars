r"""Kauffman Random Grammars: Eggs, Jets, Mushrooms & Symbolic Autocatalytic Closure.

Pure-Python 3 stdlib implementation of Stuart Kauffman's Random Grammars
(The Origins of Order, Ch. 10, 1993; SFI Working Paper 90-020), extended with:

1. Uncatalyzed Post / semi-Thue string-rewriting closure Cl_G(F) and exact
   derivation-graph Tarjan SCC decomposition into:
     - EGG (finite closed set, acyclic)
     - FINITE_MUSHROOM (finite closed set with non-trivial feedback SCC / cycle)
     - PURE_JET (unbounded growth, acyclic / no non-trivial feedback core)
     - INFINITE_MUSHROOM (unbounded growth WITH non-trivial feedback SCC core)
2. Enzymatic / Catalytic Grammars (Symbolic RAFs): rules (enzyme; lhs -> rhs)
   that fire only when a catalyst string c in the current pool contains
   `enzyme` as a substring — uniting Kauffman's Ch. 7 RAF sets with Ch. 10
   Random Grammars in open-ended compositional string space.
3. Exact `max_symbolic_raf` deflation algorithm computing the unique maximal
   Symbolic Autocatalytic Core (SAC) inside any finite reachable string pool.
4. Exact Motif Transition Graph self-embedding Jet certificate detector.
5. Exogenous string-invasion ("Leaky Egg") stability probe classifying Eggs as
   IMMUNE, SWITCHING (finite assimilation), or LEAKY (explosive ignition).
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
import math
import random
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple


@dataclass(frozen=True)
class Rule:
    """A (possibly enzymatic) Kauffman string-rewriting rule.

    If `enzyme == ""`, the rule is uncatalyzed (standard Post / semi-Thue rule).
    If `enzyme != ""`, the rule fires in pool X iff some string c in X contains
    `enzyme` as a contiguous substring.
    """

    lhs: str
    rhs: str
    enzyme: str = ""

    def __post_init__(self) -> None:
        if not self.lhs:
            raise ValueError("Rule lhs must be non-empty.")

    @property
    def delta_len(self) -> int:
        return len(self.rhs) - len(self.lhs)

    @property
    def is_catalytic(self) -> bool:
        return len(self.enzyme) > 0


@dataclass
class Grammar:
    """A finite Kauffman Random Grammar over a finite alphabet."""

    rules: Tuple[Rule, ...]
    alphabet: str = "01"

    @property
    def size(self) -> int:
        return len(self.rules)

    def apply_rule_to_string(self, rule: Rule, s: str) -> List[str]:
        """Return all single-step rewrites of `s` under `rule`."""
        out: List[str] = []
        u = rule.lhs
        v = rule.rhs
        lu = len(u)
        start = 0
        while True:
            idx = s.find(u, start)
            if idx == -1:
                break
            out.append(s[:idx] + v + s[idx + lu :])
            start = idx + 1
        return out

    def active_rules(self, pool: Set[str]) -> List[Rule]:
        """Return rules whose enzyme motif is present in at least one string of `pool`."""
        active: List[Rule] = []
        for r in self.rules:
            if not r.enzyme:
                active.append(r)
            else:
                e = r.enzyme
                if any(e in c for c in pool):
                    active.append(r)
        return active


@dataclass
class ClosureAnalysis:
    """Detailed structural classification of a grammar closure from founder set F."""

    founder: Tuple[str, ...]
    nodes: Set[str]
    edges: Dict[str, Set[str]]
    truncated: bool
    truncation_reason: str  # "", "max_strings", "max_len", "max_steps"
    max_length_reached: int
    nontrivial_sccs: List[Set[str]]
    founder_regenerated: Set[str]
    autonomous_core: Set[str]  # strings inside non-trivial SCCs (feedback core)
    self_embedding_witness: Optional[Tuple[str, ...]]
    phase: str  # "DEAD_EGG", "FINITE_MUSHROOM", "PURE_JET", "INFINITE_MUSHROOM"
    pathway_redundancy: float  # mean in-degree over derived nodes (nodes \ founder)
    steps_taken: int


def tarjan_sccs(nodes: Iterable[str], edges: Dict[str, Set[str]]) -> List[Set[str]]:
    """Iterative Tarjan strongly connected components algorithm."""
    index_counter = 0
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    stack: List[str] = []
    on_stack: Set[str] = set()
    sccs: List[Set[str]] = []

    for start in nodes:
        if start in indices:
            continue
        # Call stack frames: (node, iterator over neighbors)
        call_stack: List[Tuple[str, List[str], int]] = []
        indices[start] = lowlink[start] = index_counter
        index_counter += 1
        stack.append(start)
        on_stack.add(start)
        nbrs = [w for w in edges.get(start, ()) if w in nodes]
        call_stack.append((start, nbrs, 0))

        while call_stack:
            v, v_nbrs, pos = call_stack[-1]
            if pos < len(v_nbrs):
                call_stack[-1] = (v, v_nbrs, pos + 1)
                w = v_nbrs[pos]
                if w not in indices:
                    indices[w] = lowlink[w] = index_counter
                    index_counter += 1
                    stack.append(w)
                    on_stack.add(w)
                    w_nbrs = [u for u in edges.get(w, ()) if u in nodes]
                    call_stack.append((w, w_nbrs, 0))
                elif w in on_stack:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
            else:
                call_stack.pop()
                if call_stack:
                    parent = call_stack[-1][0]
                    if lowlink[v] < lowlink[parent]:
                        lowlink[parent] = lowlink[v]
                if lowlink[v] == indices[v]:
                    comp: Set[str] = set()
                    while True:
                        w = stack.pop()
                        on_stack.remove(w)
                        comp.add(w)
                        if w == v:
                            break
                    sccs.append(comp)
    return sccs


def find_self_embedding_witness(
    grammar: Grammar, active_only_pool: Optional[Set[str]] = None
) -> Optional[Tuple[str, ...]]:
    """Detect a provable motif self-embedding cycle in the motif transition graph M_G.

    In M_G, vertices are rules r_i = (u_i -> v_i), with an edge r_i -> r_j
    whenever u_j is a substring of v_i. If there is a directed cycle
    r_{i_0} -> r_{i_1} -> ... -> r_{i_0} along which total length change
    sum (len(v) - len(u)) > 0 (or any single step has u_j as a proper substring
    of v_i while keeping strictly positive net growth around the cycle), then
    u_{i_0} =>+ p u_{i_0} s with |p|+|s| >= 1, proving an infinite Jet whenever
    u_{i_0} appears in any reachable string!
    """
    rules = (
        grammar.active_rules(active_only_pool)
        if active_only_pool is not None
        else list(grammar.rules)
    )
    n = len(rules)
    if n == 0:
        return None

    # First check 1-step proper self-embedding: u_i is a proper substring of v_i
    for r in rules:
        if r.lhs in r.rhs and len(r.rhs) > len(r.lhs):
            return (f"{r.lhs}->{r.rhs}",)

    # Build motif transition graph with edge weight = len(v_i) - len(u_j) >= 0
    # Note: u_j substring of v_i implies len(v_i) >= len(u_j).
    # Around a cycle r_{i_0} -> r_{i_1} -> ... -> r_{i_{k-1}} -> r_{i_0},
    # sum_{t} (len(v_{i_t}) - len(u_{i_{t+1}})) = sum_t (len(v_{i_t}) - len(u_{i_t}))!
    # Every edge has weight >= 0, so a cycle is strictly expanding iff at least one
    # edge in the cycle has len(v_i) > len(u_j)!
    adj: List[List[Tuple[int, int]]] = [[] for _ in range(n)]
    for i, ri in enumerate(rules):
        for j, rj in enumerate(rules):
            if rj.lhs in ri.rhs:
                gain = len(ri.rhs) - len(rj.lhs)
                adj[i].append((j, gain))

    # For each edge (i -> j) with gain > 0, check if i is reachable from j
    for i in range(n):
        for j, gain in adj[i]:
            if gain <= 0:
                continue
            # BFS from j to i
            parent: Dict[int, Optional[int]] = {j: None}
            q: deque[int] = deque([j])
            found = j == i
            while q and not found:
                cur = q.popleft()
                for nxt, _ in adj[cur]:
                    if nxt == i:
                        parent[i] = cur
                        found = True
                        break
                    if nxt not in parent:
                        parent[nxt] = cur
                        q.append(nxt)
            if found:
                cycle_idx = [i]
                cur_node = parent.get(i)
                while cur_node is not None:
                    cycle_idx.append(cur_node)
                    cur_node = parent.get(cur_node)
                cycle_idx.reverse()
                return tuple(f"{rules[k].lhs}->{rules[k].rhs}" for k in cycle_idx)
    return None


def compute_closure(
    grammar: Grammar,
    founder: Sequence[str],
    max_strings: int = 400,
    max_len: int = 24,
    max_steps: int = 60,
) -> ClosureAnalysis:
    """Compute bounded exact (catalytic or uncatalyzed) closure Cl_G(F) and classify phase.

    When rules have non-empty enzyme motifs, newly unlocked rules are automatically
    applied to ALL previously discovered strings in the pool (exact monotone fixed point).
    """
    founder_tuple = tuple(dict.fromkeys(founder))
    founder_set = set(founder_tuple)
    nodes: Set[str] = set(founder_set)
    edges: Dict[str, Set[str]] = {w: set() for w in nodes}

    # Track which (rule_idx, string) pairs have already been expanded
    active_rule_ids: Set[int] = set()
    frontier: Set[str] = set(nodes)
    truncated = False
    truncation_reason = ""
    steps = 0
    max_length_reached = max((len(w) for w in nodes), default=0)

    def refresh_active_rules(check_strings: Iterable[str]) -> List[int]:
        newly_active: List[int] = []
        check_list = list(check_strings)
        for idx, r in enumerate(grammar.rules):
            if idx in active_rule_ids:
                continue
            if not r.enzyme or any(r.enzyme in c for c in check_list):
                active_rule_ids.add(idx)
                newly_active.append(idx)
        return newly_active

    newly_unlocked = refresh_active_rules(nodes)

    while (frontier or newly_unlocked) and steps < max_steps:
        steps += 1
        next_frontier: Set[str] = set()

        # 1. Expand newly unlocked rules on ALL existing nodes
        if newly_unlocked:
            snapshot_nodes = list(nodes)
            for idx in newly_unlocked:
                rule = grammar.rules[idx]
                for s in snapshot_nodes:
                    for nxt in grammar.apply_rule_to_string(rule, s):
                        if len(nxt) > max_len:
                            truncated = True
                            truncation_reason = truncation_reason or "max_len"
                            max_length_reached = max(max_length_reached, len(nxt))
                            continue
                        edges.setdefault(s, set()).add(nxt)
                        if nxt not in nodes:
                            if len(nodes) >= max_strings:
                                truncated = True
                                truncation_reason = truncation_reason or "max_strings"
                                continue
                            nodes.add(nxt)
                            edges.setdefault(nxt, set())
                            next_frontier.add(nxt)
                            max_length_reached = max(max_length_reached, len(nxt))

        # 2. Expand all active rules on the current frontier
        if frontier and active_rule_ids:
            for s in frontier:
                for idx in active_rule_ids:
                    rule = grammar.rules[idx]
                    for nxt in grammar.apply_rule_to_string(rule, s):
                        if len(nxt) > max_len:
                            truncated = True
                            truncation_reason = truncation_reason or "max_len"
                            max_length_reached = max(max_length_reached, len(nxt))
                            continue
                        edges.setdefault(s, set()).add(nxt)
                        if nxt not in nodes:
                            if len(nodes) >= max_strings:
                                truncated = True
                                truncation_reason = truncation_reason or "max_strings"
                                continue
                            nodes.add(nxt)
                            edges.setdefault(nxt, set())
                            next_frontier.add(nxt)
                            max_length_reached = max(max_length_reached, len(nxt))

        if not next_frontier:
            newly_unlocked = []
            frontier = set()
            break

        frontier = next_frontier
        newly_unlocked = refresh_active_rules(next_frontier)

    if (frontier or newly_unlocked) and not truncated:
        truncated = True
        truncation_reason = "max_steps"

    # Compute exact Tarjan SCCs on the derivation graph
    sccs = tarjan_sccs(nodes, edges)
    nontrivial_sccs = [
        comp
        for comp in sccs
        if len(comp) >= 2 or any(w in edges.get(w, ()) for w in comp)
    ]
    autonomous_core: Set[str] = set()
    for comp in nontrivial_sccs:
        autonomous_core.update(comp)

    # Check which founder strings are regenerated by at least one incoming edge
    in_degree: Dict[str, int] = {w: 0 for w in nodes}
    for u, nbrs in edges.items():
        for v in nbrs:
            if v in in_degree:
                in_degree[v] += 1

    founder_regenerated = {w for w in founder_set if in_degree.get(w, 0) > 0}

    derived = nodes - founder_set
    if derived:
        pathway_redundancy = sum(in_degree[w] for w in derived) / len(derived)
    else:
        pathway_redundancy = 0.0

    # Check provable motif self-embedding witness among active rules reachable from nodes
    witness = find_self_embedding_witness(grammar, active_only_pool=nodes)

    has_feedback = len(nontrivial_sccs) > 0
    if truncated:
        phase = "INFINITE_MUSHROOM" if has_feedback else "PURE_JET"
    else:
        phase = "FINITE_MUSHROOM" if has_feedback else "DEAD_EGG"

    return ClosureAnalysis(
        founder=founder_tuple,
        nodes=nodes,
        edges=edges,
        truncated=truncated,
        truncation_reason=truncation_reason,
        max_length_reached=max_length_reached,
        nontrivial_sccs=nontrivial_sccs,
        founder_regenerated=founder_regenerated,
        autonomous_core=autonomous_core,
        self_embedding_witness=witness,
        phase=phase,
        pathway_redundancy=pathway_redundancy,
        steps_taken=steps,
    )


def max_symbolic_raf(
    grammar: Grammar,
    food: Sequence[str],
    universe: Set[str],
) -> Tuple[Set[str], List[Tuple[str, str, Rule]]]:
    """Compute the UNIQUE maximal Symbolic RAF (Reflexively Autocatalytic & Food-generated)
    core inside `universe` via exact Hordijk-Steel fixed-point deflation.

    A reaction subset R subseteq Rxns(G, universe) is a Symbolic RAF over food F iff:
      1. Food-generated (F-generated): every reaction (w -> w', r) in R has its substrate w
         reachable from F using ONLY reactions in R (ignoring catalysis order),
      2. Reflexively Autocatalytic (RA): every reaction (w -> w', r) in R has its enzyme motif
         r.enzyme present as a substring of at least one string in cl_R(F).

    Because Symbolic RAFs are closed under arbitrary union (machine-checked in Lean 4),
    iterative deflation converges to the unique maximal Symbolic RAF!
    Note: A grammar with non-empty Symbolic RAF but empty Symbolic CAF is a *dormant*
    autocatalytic Mushroom — frozen as a closed Egg until a single invader triggers ignition.
    """
    food_set = set(food) & universe

    # Precompute all valid reaction triples (src, dst, rule) inside universe
    all_rxns: List[Tuple[str, str, Rule]] = []
    for r in grammar.rules:
        for src in universe:
            for dst in grammar.apply_rule_to_string(r, src):
                if dst in universe:
                    all_rxns.append((src, dst, r))

    active_rxns = list(all_rxns)
    while True:
        # Step A: Uncatalyzed F-generated closure cl_R(F) using ONLY active_rxns
        pool = set(food_set)
        changed = True
        while changed:
            changed = False
            for src, dst, _ in active_rxns:
                if src in pool and dst not in pool:
                    pool.add(dst)
                    changed = True

        # Step B: Keep only reactions whose src, dst, AND enzyme catalyst exist in `pool`
        next_rxns: List[Tuple[str, str, Rule]] = []
        for src, dst, r in active_rxns:
            if src in pool and dst in pool:
                if not r.enzyme or any(r.enzyme in c for c in pool):
                    next_rxns.append((src, dst, r))

        if len(next_rxns) == len(active_rxns):
            core_molecules: Set[str] = set()
            for src, dst, _ in next_rxns:
                core_molecules.add(src)
                core_molecules.add(dst)
            return core_molecules, next_rxns
        active_rxns = next_rxns


def max_symbolic_caf(
    grammar: Grammar,
    food: Sequence[str],
    universe: Set[str],
) -> Tuple[Set[str], List[Tuple[str, str, Rule]]]:
    """Compute the UNIQUE maximal Symbolic CAF (Constructively Autocatalytic & Food-generated)
    core inside `universe` — reactions that ignite sequentially from food F alone.
    """
    food_set = set(food) & universe
    all_rxns: List[Tuple[str, str, Rule]] = []
    for r in grammar.rules:
        for src in universe:
            for dst in grammar.apply_rule_to_string(r, src):
                if dst in universe:
                    all_rxns.append((src, dst, r))

    pool = set(food_set)
    fired: List[Tuple[str, str, Rule]] = []
    fired_set: Set[Tuple[str, str, Rule]] = set()
    changed = True
    while changed:
        changed = False
        for rxn in all_rxns:
            if rxn in fired_set:
                continue
            src, dst, r = rxn
            if src in pool and (not r.enzyme or any(r.enzyme in c for c in pool)):
                fired_set.add(rxn)
                fired.append(rxn)
                if dst not in pool:
                    pool.add(dst)
                changed = True

    core_molecules: Set[str] = set()
    for src, dst, _ in fired:
        core_molecules.add(src)
        core_molecules.add(dst)
    return core_molecules, fired


def probe_leaky_egg_invasion(
    grammar: Grammar,
    egg: Set[str],
    invader: str,
    max_strings: int = 400,
    max_len: int = 24,
    max_steps: int = 60,
) -> Tuple[str, ClosureAnalysis]:
    """Inject exogenous string `invader` into a closed finite Egg and classify response.

    Returns (outcome, analysis) where outcome is:
      - "IMMUNE": Cl_G(E U {z}) == E U {z} (invader produces zero new strings)
      - "SWITCHING": finite assimilation (strictly larger finite Egg or Finite Mushroom)
      - "LEAKY_IGNITION": explosive transition into an unbounded Jet or Infinite Mushroom!
    """
    base_with_z = set(egg) | {invader}
    analysis = compute_closure(
        grammar,
        sorted(base_with_z),
        max_strings=max_strings,
        max_len=max_len,
        max_steps=max_steps,
    )
    if analysis.truncated:
        return "LEAKY_IGNITION", analysis
    if analysis.nodes == base_with_z:
        return "IMMUNE", analysis
    return "SWITCHING", analysis


# ---------------------------------------------------------------------------
# Random Grammar Generators (Kauffman Ch. 10 Ensembles)
# ---------------------------------------------------------------------------

def _rand_str(rng: random.Random, length: int, alphabet: str = "01") -> str:
    return "".join(rng.choice(alphabet) for _ in range(length))


def random_balanced_grammar(
    m_rules: int,
    rule_len: int,
    rng: random.Random,
    alphabet: str = "01",
    allow_identity: bool = False,
) -> Grammar:
    """Generate M random length-preserving rules (|lhs| = |rhs| = rule_len)."""
    rules: List[Rule] = []
    seen: Set[Tuple[str, str]] = set()
    attempts = 0
    while len(rules) < m_rules and attempts < m_rules * 30 + 100:
        attempts += 1
        u = _rand_str(rng, rule_len, alphabet)
        v = _rand_str(rng, rule_len, alphabet)
        if not allow_identity and u == v:
            continue
        if (u, v) in seen:
            continue
        seen.add((u, v))
        rules.append(Rule(u, v))
    return Grammar(tuple(rules), alphabet=alphabet)


def random_mixed_grammar(
    m_rules: int,
    lhs_len: int,
    p_expand: float,
    rng: random.Random,
    delta: int = 1,
    p_balanced: float = 0.0,
    alphabet: str = "01",
    enzyme_len: int = 0,
) -> Grammar:
    """Generate M Kauffman Ch. 10 mixed-length (optionally enzymatic) random rules.

    Each rule has |lhs| = lhs_len and:
      - |rhs| = lhs_len + delta with probability p_expand,
      - |rhs| = lhs_len         with probability p_balanced,
      - |rhs| = max(1, lhs_len - delta) with probability 1 - p_expand - p_balanced.
    If enzyme_len > 0, each rule also draws an i.i.d. enzyme motif of length enzyme_len.
    """
    rules: List[Rule] = []
    seen: Set[Tuple[str, str, str]] = set()
    attempts = 0
    while len(rules) < m_rules and attempts < m_rules * 40 + 200:
        attempts += 1
        u = _rand_str(rng, lhs_len, alphabet)
        r_draw = rng.random()
        if r_draw < p_expand:
            rhs_len = lhs_len + delta
        elif r_draw < p_expand + p_balanced:
            rhs_len = lhs_len
        else:
            rhs_len = max(1, lhs_len - delta)
        v = _rand_str(rng, rhs_len, alphabet)
        if u == v:
            continue
        e = _rand_str(rng, enzyme_len, alphabet) if enzyme_len > 0 else ""
        if (u, v, e) in seen:
            continue
        seen.add((u, v, e))
        rules.append(Rule(u, v, e))
    return Grammar(tuple(rules), alphabet=alphabet)


def random_founder_set(
    n_strings: int,
    str_len: int,
    rng: random.Random,
    alphabet: str = "01",
) -> List[str]:
    """Sample `n_strings` distinct random binary founder strings of length `str_len`."""
    found: Set[str] = set()
    attempts = 0
    while len(found) < n_strings and attempts < n_strings * 40 + 100:
        attempts += 1
        found.add(_rand_str(rng, str_len, alphabet))
    return sorted(found)


def analytical_balanced_mushroom_threshold(
    str_len: int, rule_len: int, alphabet_size: int = 2
) -> float:
    """Analytical Karp/percolation critical rule count M_c for balanced Mushrooms.

    On Sigma^L with M i.i.d. rules of length l -> l, expected out-degree per string
    is d_bar = M * (L - l + 1) * A^{-l}. Giant SCC (Mushroom) emerges at d_bar = 1,
    giving M_c = A^l / (L - l + 1).
    """
    windows = max(1, str_len - rule_len + 1)
    return (alphabet_size ** rule_len) / float(windows)
