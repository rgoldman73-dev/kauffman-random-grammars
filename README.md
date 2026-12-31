# Kauffman Random Grammars: Eggs, Jets, Mushrooms, Inhibition, Self-Encoding & Symbolic Assembly

A comprehensive mathematical theory, pure-Python phase-space engine, and **359-declaration machine-checked Lean 4.36.0 formalization** of **Stuart Kauffman's Random Grammars** (*The Origins of Order*, Chapter 10, pp. 369–404, 1993; Santa Fe Institute Working Paper 90-020), extended across three unexplored frontiers:

1. **Enzymatic / Symbolic Autocatalytic Grammars (Symbolic RAFs vs. CAFs)** — uniting Kauffman's Ch. 7 RAF sets with Ch. 10 string-rewriting closure in $\Sigma^*$.
2. **Inhibitory Random Grammars** — non-monotonic regulatory repression that breaks RAF union-closure, creates **Self-Braking Jets** (amplifying bounded Finite Mushrooms), and produces **Bistable Symbolic Cell Types** (bridging Part II Ch. 10 directly to Part III Ch. 12–13!).
3. **Higher-Order Self-Encoding Grammars ("Strings-as-Rules") & Assembly-Theory Signatures** — zero-external-grammar spontaneous rule invention, self-compiling Quine cores, and exact Assembly Depth × Pathway Redundancy phase separation.

## Summary of Quantitative Discoveries (7 Experiments)

| Experiment | Headline Discovery |
| :--- | :--- |
| **Exp 1 — Balanced Mushroom Universal Collapse** | Across $(L,\ell) \in \{(7,4),(8,4),(8,5)\}$ ($M_c = 2^\ell/(L-\ell+1) \in \{3.2, 4.0, 8.0\}$), Mushroom crystallization collapses onto $\bar{d} = M/M_c$: at $\bar{d}=1.25$, $(7,4)$ ($M=5$) and $(8,5)$ ($M=10$) match identically (`P(Mushroom)=0.4125`, `core=0.193` vs `0.191`). |
| **Exp 2 — 2D Egg–Jet–Mushroom Phase Atlas** | $p_{\text{expand}}=0 \implies$ **100% Dead Eggs**; $p_{\text{expand}}=1 \implies$ **0% Mushrooms** (only Dead Eggs & Pure Jets — both proved in Lean 4!). **Finite Mushrooms** peak on a narrow mixed-length ridge (`12.5%` at $p_{\text{expand}}=0.30, M=10$); **Infinite Mushrooms** hit `95%–100%` for $p_{\text{expand}} \in [0.45, 0.75]$. |
| **Exp 3 — Dormant Symbolic RAF Gap** | As enzyme specificity rises ($\ell_E = 4 \to 5 \to 6$), the metastable gap where a **Symbolic RAF exists (`RAF ≠ ∅`) but cannot self-ignite (`CAF = ∅`)** jumps from **`13.3%` → `36.7%` → `68.3%`** ($M=6, \ell_E=6$). |
| **Exp 4 — Superheated "Leaky Eggs"** | Injecting a single random 5-bit string into closed Eggs shifts from `69.2%` Immune ($M=2$) → peak `42.1%` Finite Switch ($M=8$) → **`51.4%` Explosive Ignition** ($M=12$) → **`100.0%` Superheated Leaky Eggs** ($M=28$). |
| **Exp 5 — Self-Braking Jets & Bistable Cell Types** | Adding inhibition ($p_{\text{inh}}=0.70, \ell_H=4$) to runaway expanding grammars (`93.75%` unbounded, `0.0%` Finite Mushrooms at $p_{\text{inh}}=0$) rescues **`43.2%`** into finite homeostasis and amplifies **Finite Mushrooms from `0.0% → 18.75%`** (`79.5%` rescued at $p_{\text{inh}}=1.0$). On balanced enzymatic grammars, inhibition induces **`74%` non-monotonic suppression** and **`51%` incompatible bistable Symbolic Cell Types** (`0%` without inhibition). |
| **Exp 6 — Self-Encoding Rule Bootstrapping** | With **ZERO external grammar rules** (`Promoter "110", l=3, L=10`), just 3 random 10-bit seed strings achieve **`21.75×` spontaneous rule amplification**; at seed size 8, **`71.7%`** invent `26+` new rules and form a self-compiling Quine SCC (`100%` for `l=2, L=8`). |
| **Exp 7 — Assembly-Theory Phase Signature** | Across `699` closures, `PURE_JET` and `INFINITE_MUSHROOM` share similar mean depth (`4.31` vs `4.54`), yet `INFINITE_MUSHROOM` exhibits **+76% higher pathway convergence** (`in_deg = 2.77` vs `1.57`), `66.5%` feedback core (`0.0%` for Pure Jets), and **6.3×** higher assembly complexity product than Dead Eggs (`6.98` vs `1.10`). |

## Machine-Checked Lean 4.36.0 Proofs (**359 Verified Declarations**)

Both standalone Lean 4.36.0 + Mathlib v4.36.0 modules pass with **zero `sorry`, zero warnings, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)**:

- **`lean/RandomGrammars.lean` (138 declarations):** Theorems 1–7 (Weight-Decreasing No-Mushroom, Strict-Expansion No-Mushroom, Non-Expanding No-Jet, Self-Embedding Pumping & Infinite Jet, Scott-Continuous Catalytic Closure Operator, Symbolic RAF Union-Closure & Unique Maximal Core, Constructive Leaky-Egg Ignition).
- **`lean/ExtendedRandomGrammars.lean` (221 declarations):** Theorems 8–12 (Breakdown of Union-Closure under Inhibition, Constructive Inhibitory Bistable Toggle Switch, Self-Braking Jet Infinite-to-Finite Collapse, Universal Self-Encoding Closure Operator & 2-String Mutual Quine Core, Symbolic Assembly Depth Triangle Inequality & SCC Bound).

## Phase Diagrams & Figures

![Balanced Mushroom Percolation & 2D Egg-Jet-Mushroom Phase Diagram](results/figures/phase_diagram_egg_jet_mushroom.svg)

![Symbolic RAF Crystallization & Leaky-Egg Invasion](results/figures/catalytic_ignition_and_leaky_eggs.svg)

![Inhibitory Self-Braking Jets & Bistable Symbolic Cell Types](results/figures/inhibitory_self_braking_and_bistability.svg)

![Self-Encoding Bootstrapping & Assembly-Theory Phase Signatures](results/figures/self_encoding_and_assembly_signature.svg)

## Repository Layout

```text
kauffman-random-grammars/
├── src/
│   ├── random_grammars.py                              # Core closure, Tarjan SCC, Symbolic RAF/CAF & Leaky-Egg engine
│   └── extended_grammars.py                            # Inhibitory, Self-Encoding ("Strings-as-Rules") & Assembly engine
├── tests/
│   ├── test_random_grammars.py                         # 7 core unit tests
│   └── test_extended_grammars.py                       # 5 extension unit tests
├── scripts/
│   ├── run_experiments.py                              # Exp 1–4 + SVGs (~3.4s)
│   └── run_deep_experiments.py                         # Exp 5–7 + SVGs (~3.5s)
├── results/
│   ├── experiment_results.json                         # Exp 1–4 data
│   ├── deep_experiment_results.json                    # Exp 5–7 data
│   └── figures/
│       ├── phase_diagram_egg_jet_mushroom.svg
│       ├── catalytic_ignition_and_leaky_eggs.svg
│       ├── inhibitory_self_braking_and_bistability.svg
│       └── self_encoding_and_assembly_signature.svg
├── lean/
│   ├── RandomGrammars.lean                             # Lean 4.36.0 Theorems 1–7 (138 declarations)
│   ├── ExtendedRandomGrammars.lean                     # Lean 4.36.0 Theorems 8–12 (221 declarations)
│   ├── lean-toolchain                                  # leanprover/lean4:v4.36.0
│   └── lakefile.toml                                   # Mathlib v4.36.0 manifest
├── REPORT.md                                           # Full technical monograph
├── LICENSE                                             # Apache 2.0
└── README.md
```

## Quick Start

Zero third-party Python dependencies (pure Python 3.10+ stdlib):

```bash
# Run all 12 unit tests (7 core + 5 extended)
python3 tests/test_random_grammars.py
python3 tests/test_extended_grammars.py

# Reproduce all 7 experiments & regenerate JSON + 4 SVG figures (~6.9s total)
python3 scripts/run_experiments.py
python3 scripts/run_deep_experiments.py
```

### Lean 4 Verification

```bash
cd lean
lake build RandomGrammars ExtendedRandomGrammars
```

See [`REPORT.md`](REPORT.md) for the complete mathematical exposition, theorem catalog, and empirical tables.
