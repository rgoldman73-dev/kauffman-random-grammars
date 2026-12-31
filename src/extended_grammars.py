r"""Deep Extensions of Kauffman Random Grammars:
  1. Inhibitory Random Grammars (Non-monotonic regulatory closure, Self-Braking Jets,
     and Multi-Stable Symbolic Cell Types / Bistable Switches).
  2. Higher-Order Self-Encoding Grammars ("Strings-as-Rules": zero external grammar table,
     spontaneous rule invention, and self-compiling Quine cores).
  3. Symbolic Assembly Index & Pathway Redundancy Signatures separating Eggs,
     Pure Jets, Finite Mushrooms, and Infinite Mushrooms.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import math
import random
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

from random_grammars import (
    ClosureAnalysis,
    Grammar,
    Rule,
    compute_closure,
    tarjan_sccs,
)


# ===========================================================================
# 1. Inhibitory Random Grammars (Non-Monotonic Symbolic Regulatory Systems)
# ===========================================================================

@dataclass(frozen=True)
class InhibitoryRule:
    """A Kauffman string-rewriting rule with optional activator (`enzyme`)
    and optional repressor (`inhibitor`).

    Fires in pool X iff:
      - substrate p + lhs + s is in X,
      - (enzyme == "" or exists c in X with enzyme in c), AND
      - (inhibitor == "" or forall z in X, inhibitor not in z).
    """

    lhs: str
    rhs: str
    enzyme: str = ""
    inhibitor: str = ""

    def __post_init__(self) -> None:
        if not self.lhs:
            raise ValueError("InhibitoryRule lhs must be non-empty.")

    def to_uninhibited(self) -> Rule:
        return Rule(self.lhs, self.rhs, self.enzyme)


@dataclass
class InhibitoryGrammar:
    """Finite set of inhibitory/catalytic string-rewriting rules."""

    rules: Tuple[InhibitoryRule, ...]
    alphabet: str = "01"

    def to_uninhibited(self) -> Grammar:
        return Grammar(tuple(r.to_uninhibited() for r in self.rules), self.alphabet)

    def apply_rule_to_string(self, rule: InhibitoryRule, s: str) -> List[str]:
        out: List[str] = []
        u, v = rule.lhs, rule.rhs
        lu = len(u)
        start = 0
        while True:
            idx = s.find(u, start)
            if idx == -1:
                break
            out.append(s[:idx] + v + s[idx + lu :])
            start = idx + 1
        return out

    def active_rules(self, pool: Set[str]) -> List[InhibitoryRule]:
        """Return rules that are BOTH activated and NOT inhibited in `pool`."""
        active: List[InhibitoryRule] = []
        for r in self.rules:
            if r.enzyme and not any(r.enzyme in c for c in pool):
                continue
            if r.inhibitor and any(r.inhibitor in z for z in pool):
                continue
            active.append(r)
        return active


@dataclass
class InhibitoryClosureAnalysis:
    """Result of synchronous generational inhibitory closure."""

    founder: Tuple[str, ...]
    nodes: Set[str]
    edges: Dict[str, Set[str]]
    truncated: bool
    truncation_reason: str
    nontrivial_sccs: List[Set[str]]
    rules_inhibited_during_run: int
    self_braked: bool  # True if at least one rule fired early and was later silenced by products
    phase: str  # "DEAD_EGG", "FINITE_MUSHROOM", "PURE_JET", "INFINITE_MUSHROOM"
    steps_taken: int


def compute_inhibitory_closure(
    grammar: InhibitoryGrammar,
    founder: Sequence[str],
    max_strings: int = 200,
    max_len: int = 16,
    max_steps: int = 35,
) -> InhibitoryClosureAnalysis:
    """Synchronous generational closure under inhibitory rules.

    Because inhibition is non-monotonic, rules active at generation t can become
    silenced at generation t+1 once a repressor motif is synthesized ("self-braking").
    """
    founder_tuple = tuple(dict.fromkeys(founder))
    nodes: Set[str] = set(founder_tuple)
    edges: Dict[str, Set[str]] = {w: set() for w in nodes}

    ever_fired: Set[int] = set()
    silenced_after_firing: Set[int] = set()
    truncated = False
    truncation_reason = ""
    steps = 0

    while steps < max_steps:
        steps += 1
        # Evaluate which rules are currently uninhibited & activated in current pool
        active_indices: List[int] = []
        for idx, r in enumerate(grammar.rules):
            if r.enzyme and not any(r.enzyme in c for c in nodes):
                continue
            if r.inhibitor and any(r.inhibitor in z for z in nodes):
                if idx in ever_fired:
                    silenced_after_firing.add(idx)
                continue
            active_indices.append(idx)

        if not active_indices:
            break

        # Fire all currently active rules synchronously against current pool
        new_nodes: Set[str] = set()
        new_edges: List[Tuple[str, str]] = []
        snapshot = list(nodes)
        for idx in active_indices:
            r = grammar.rules[idx]
            fired_this_rule = False
            for s in snapshot:
                for nxt in grammar.apply_rule_to_string(r, s):
                    fired_this_rule = True
                    if len(nxt) > max_len:
                        truncated = True
                        truncation_reason = truncation_reason or "max_len"
                        continue
                    new_edges.append((s, nxt))
                    if nxt not in nodes:
                        if len(nodes) + len(new_nodes) >= max_strings:
                            truncated = True
                            truncation_reason = truncation_reason or "max_strings"
                            continue
                        new_nodes.add(nxt)
            if fired_this_rule:
                ever_fired.add(idx)

        for u, v in new_edges:
            edges.setdefault(u, set()).add(v)

        if not new_nodes:
            break

        for w in new_nodes:
            nodes.add(w)
            edges.setdefault(w, set())

    # Final check for rules that fired on the last step and are now silenced
    for idx in ever_fired:
        r = grammar.rules[idx]
        if r.inhibitor and any(r.inhibitor in z for z in nodes):
            silenced_after_firing.add(idx)

    sccs = tarjan_sccs(nodes, edges)
    nontrivial_sccs = [
        comp
        for comp in sccs
        if len(comp) >= 2 or any(w in edges.get(w, ()) for w in comp)
    ]
    has_feedback = len(nontrivial_sccs) > 0
    if truncated:
        phase = "INFINITE_MUSHROOM" if has_feedback else "PURE_JET"
    else:
        phase = "FINITE_MUSHROOM" if has_feedback else "DEAD_EGG"

    return InhibitoryClosureAnalysis(
        founder=founder_tuple,
        nodes=nodes,
        edges=edges,
        truncated=truncated,
        truncation_reason=truncation_reason,
        nontrivial_sccs=nontrivial_sccs,
        rules_inhibited_during_run=len(silenced_after_firing),
        self_braked=(len(silenced_after_firing) > 0 and not truncated),
        phase=phase,
        steps_taken=steps,
    )


def random_inhibitory_grammar(
    m_rules: int,
    lhs_len: int,
    p_expand: float,
    p_inhibit: float,
    inhibitor_len: int,
    rng: random.Random,
    delta: int = 1,
    enzyme_len: int = 0,
    alphabet: str = "01",
) -> InhibitoryGrammar:
    """Generate M random mixed-length rules where each rule carries an independent
    inhibitor motif of length `inhibitor_len` with probability `p_inhibit`.
    """
    rules: List[InhibitoryRule] = []
    seen: Set[Tuple[str, str, str, str]] = set()
    attempts = 0
    while len(rules) < m_rules and attempts < m_rules * 40 + 200:
        attempts += 1
        u = "".join(rng.choice(alphabet) for _ in range(lhs_len))
        rhs_len = lhs_len + delta if rng.random() < p_expand else max(1, lhs_len - delta)
        v = "".join(rng.choice(alphabet) for _ in range(rhs_len))
        if u == v:
            continue
        e = "".join(rng.choice(alphabet) for _ in range(enzyme_len)) if enzyme_len > 0 else ""
        h = (
            "".join(rng.choice(alphabet) for _ in range(inhibitor_len))
            if (inhibitor_len > 0 and rng.random() < p_inhibit)
            else ""
        )
        key = (u, v, e, h)
        if key in seen:
            continue
        seen.add(key)
        rules.append(InhibitoryRule(u, v, e, h))
    return InhibitoryGrammar(tuple(rules), alphabet=alphabet)


# ===========================================================================
# 2. Higher-Order Self-Encoding Grammars ("Strings-as-Rules")
# ===========================================================================

@dataclass(frozen=True)
class SelfEncodingCodec:
    """Universal syntactic codec Phi: Sigma^* -> List[Rule] with ZERO external grammar.

    Scans any string `w` for promoter tag `promoter`. Whenever `promoter` occurs at
    position `i` and enough bits follow, it decodes a live rewrite rule:
      - `lhs` = next `lhs_len` bits,
      - `mode_bit` (if `allow_length_change`) selects rhs length `lhs_len + 1` ('1')
        or `lhs_len - 1` ('0'); otherwise `rhs_len = lhs_len` (balanced).
      - `rhs` = following `rhs_len` bits.
    Identity rules (lhs == rhs) are skipped.
    """

    promoter: str = "110"
    lhs_len: int = 3
    allow_length_change: bool = False
    delta: int = 1

    def decode_rules(self, w: str) -> List[Rule]:
        rules: List[Rule] = []
        p_len = len(self.promoter)
        start = 0
        while True:
            idx = w.find(self.promoter, start)
            if idx == -1:
                break
            pos = idx + p_len
            if self.allow_length_change:
                if pos + self.lhs_len + 1 <= len(w):
                    lhs = w[pos : pos + self.lhs_len]
                    mode = w[pos + self.lhs_len]
                    rhs_len = (
                        self.lhs_len + self.delta
                        if mode == "1"
                        else max(1, self.lhs_len - self.delta)
                    )
                    r_start = pos + self.lhs_len + 1
                    if r_start + rhs_len <= len(w):
                        rhs = w[r_start : r_start + rhs_len]
                        if lhs != rhs:
                            rules.append(Rule(lhs, rhs))
            else:
                if pos + 2 * self.lhs_len <= len(w):
                    lhs = w[pos : pos + self.lhs_len]
                    rhs = w[pos + self.lhs_len : pos + 2 * self.lhs_len]
                    if lhs != rhs:
                        rules.append(Rule(lhs, rhs))
            start = idx + 1
        return rules


@dataclass
class SelfEncodingAnalysis:
    """Result of higher-order strings-as-rules closure from a seed pool F."""

    seed: Tuple[str, ...]
    nodes: Set[str]
    edges: Dict[str, Set[str]]
    initial_rules: Set[Rule]
    final_rules: Set[Rule]
    invented_rules: Set[Rule]  # rules decoded ONLY from newly synthesized strings!
    nontrivial_sccs: List[Set[str]]
    quine_core: Set[str]  # strings inside SCCs that decode at least one rule
    truncated: bool
    steps_taken: int


def compute_self_encoding_closure(
    codec: SelfEncodingCodec,
    seed: Sequence[str],
    max_strings: int = 220,
    max_len: int = 18,
    max_steps: int = 25,
) -> SelfEncodingAnalysis:
    """Run higher-order self-encoding closure where the pool X IS its own grammar."""
    seed_tuple = tuple(dict.fromkeys(seed))
    nodes: Set[str] = set(seed_tuple)
    edges: Dict[str, Set[str]] = {w: set() for w in nodes}

    initial_rules: Set[Rule] = set()
    for w in nodes:
        initial_rules.update(codec.decode_rules(w))
    active_rules: Set[Rule] = set(initial_rules)

    frontier_strings: Set[str] = set(nodes)
    new_rules_frontier: Set[Rule] = set(initial_rules)
    truncated = False
    steps = 0

    def apply_rule(r: Rule, s: str) -> List[str]:
        out: List[str] = []
        u, v = r.lhs, r.rhs
        lu = len(u)
        pos = 0
        while True:
            idx = s.find(u, pos)
            if idx == -1:
                break
            out.append(s[:idx] + v + s[idx + lu :])
            pos = idx + 1
        return out

    while (frontier_strings or new_rules_frontier) and steps < max_steps:
        steps += 1
        next_strings: Set[str] = set()
        snapshot_nodes = list(nodes)

        # 1. Apply newly invented rules to ALL existing strings
        if new_rules_frontier:
            for r in new_rules_frontier:
                for s in snapshot_nodes:
                    for nxt in apply_rule(r, s):
                        if len(nxt) > max_len:
                            truncated = True
                            continue
                        edges.setdefault(s, set()).add(nxt)
                        if nxt not in nodes:
                            if len(nodes) + len(next_strings) >= max_strings:
                                truncated = True
                                continue
                            next_strings.add(nxt)

        # 2. Apply all active rules to newly discovered strings
        if frontier_strings and active_rules:
            for s in frontier_strings:
                for r in active_rules:
                    for nxt in apply_rule(r, s):
                        if len(nxt) > max_len:
                            truncated = True
                            continue
                        edges.setdefault(s, set()).add(nxt)
                        if nxt not in nodes:
                            if len(nodes) + len(next_strings) >= max_strings:
                                truncated = True
                                continue
                            next_strings.add(nxt)

        if not next_strings:
            break

        next_rules: Set[Rule] = set()
        for w in next_strings:
            nodes.add(w)
            edges.setdefault(w, set())
            for r in codec.decode_rules(w):
                if r not in active_rules:
                    active_rules.add(r)
                    next_rules.add(r)

        frontier_strings = next_strings
        new_rules_frontier = next_rules

    sccs = tarjan_sccs(nodes, edges)
    nontrivial_sccs = [
        comp
        for comp in sccs
        if len(comp) >= 2 or any(w in edges.get(w, ()) for w in comp)
    ]
    quine_core: Set[str] = set()
    for comp in nontrivial_sccs:
        if any(codec.decode_rules(w) for w in comp):
            quine_core.update(comp)

    return SelfEncodingAnalysis(
        seed=seed_tuple,
        nodes=nodes,
        edges=edges,
        initial_rules=initial_rules,
        final_rules=active_rules,
        invented_rules=active_rules - initial_rules,
        nontrivial_sccs=nontrivial_sccs,
        quine_core=quine_core,
        truncated=truncated,
        steps_taken=steps,
    )


# ===========================================================================
# 3. Symbolic Assembly Index & Pathway Redundancy Signature
# ===========================================================================

@dataclass
class AssemblySignature:
    """Exact Assembly-Theory observables on a grammar derivation graph D(G, F)."""

    phase: str
    n_derived: int
    max_assembly_depth: int
    mean_assembly_depth: float
    mean_in_degree: float
    mean_log2_dag_paths: float  # mean log2(# shortest-layer/DAG synthesis pathways)
    feedback_fraction: float    # fraction of nodes inside non-trivial SCCs
    assembly_complexity_product: float  # max_assembly_depth * mean_log2_dag_paths


def compute_assembly_signature(analysis: ClosureAnalysis) -> AssemblySignature:
    r"""Compute exact BFS Minimal Assembly Depth a_G(w) and Layered DAG Pathway
    Multiplicity for every derived string w in Cl_G(F) \ F.

    - Minimal Assembly Depth a_G(w) = exact shortest derivation distance from founder F.
    - Layered DAG Pathway Count pi(w) = number of distinct strictly-depth-increasing
      derivation paths from F to w (plus cycle bonus reflected in feedback_fraction & in_degree).
    """
    founder_set = set(analysis.founder)
    depth: Dict[str, int] = {}
    q: deque[str] = deque()
    for f in founder_set:
        if f in analysis.nodes:
            depth[f] = 0
            q.append(f)

    while q:
        u = q.popleft()
        du = depth[u]
        for v in analysis.edges.get(u, ()):
            if v in analysis.nodes and v not in depth:
                depth[v] = du + 1
                q.append(v)

    # Exact in-degree on derivation graph
    in_deg: Dict[str, int] = {w: 0 for w in analysis.nodes}
    for u, nbrs in analysis.edges.items():
        if u not in analysis.nodes:
            continue
        for v in nbrs:
            if v in in_deg:
                in_deg[v] += 1

    # Exact DP for number of strictly-depth-increasing DAG synthesis paths from F
    # (capped at 10^12 to prevent float overflow while preserving exact log2 scaling)
    CAP = 10**12
    dag_paths: Dict[str, int] = {f: 1 for f in founder_set if f in depth}
    by_depth: Dict[int, List[str]] = {}
    for w, d in depth.items():
        by_depth.setdefault(d, []).append(w)

    max_d = max(by_depth.keys(), default=0)
    for d in range(0, max_d):
        for u in by_depth.get(d, ()):
            pu = dag_paths.get(u, 0)
            if pu == 0:
                continue
            for v in analysis.edges.get(u, ()):
                if v in depth and depth[v] > d:
                    dag_paths[v] = min(CAP, dag_paths.get(v, 0) + pu)

    derived = [w for w in depth if w not in founder_set]
    if not derived:
        return AssemblySignature(
            phase=analysis.phase,
            n_derived=0,
            max_assembly_depth=0,
            mean_assembly_depth=0.0,
            mean_in_degree=0.0,
            mean_log2_dag_paths=0.0,
            feedback_fraction=0.0,
            assembly_complexity_product=0.0,
        )

    max_a = max(depth[w] for w in derived)
    mean_a = sum(depth[w] for w in derived) / len(derived)
    mean_in = sum(in_deg[w] for w in derived) / len(derived)
    mean_log_p = sum(math.log2(max(1, dag_paths.get(w, 1))) for w in derived) / len(derived)
    fb_frac = len(analysis.autonomous_core) / max(1, len(analysis.nodes))

    return AssemblySignature(
        phase=analysis.phase,
        n_derived=len(derived),
        max_assembly_depth=max_a,
        mean_assembly_depth=round(mean_a, 4),
        mean_in_degree=round(mean_in, 4),
        mean_log2_dag_paths=round(mean_log_p, 4),
        feedback_fraction=round(fb_frac, 4),
        assembly_complexity_product=round(max_a * mean_log_p, 4),
    )
