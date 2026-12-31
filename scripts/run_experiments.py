"""Reproducible experiments & SVG phase diagrams for Kauffman Random Grammars.

Runs 4 core experiments:
  Exp 1: Balanced Grammar Mushroom Percolation & Universal Data Collapse (d_bar = M / M_c)
  Exp 2: 2D Phase Diagram of Mixed-Length Grammars (Dead Egg / Finite Mushroom / Pure Jet / Inf Mushroom)
  Exp 3: Enzymatic Grammars — Symbolic RAF vs Symbolic CAF Crystallization & Dormant RAF Window
  Exp 4: Exogenous String Invasion & "Leaky Egg" Explosive Ignition Across Grammar Density

Outputs:
  results/experiment_results.json
  results/figures/phase_diagram_egg_jet_mushroom.svg
  results/figures/catalytic_ignition_and_leaky_eggs.svg
"""

from __future__ import annotations

import json
import os
import random
import sys
import time
from typing import Dict, List, Tuple

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

from random_grammars import (
    Grammar,
    analytical_balanced_mushroom_threshold,
    compute_closure,
    max_symbolic_caf,
    max_symbolic_raf,
    probe_leaky_egg_invasion,
    random_balanced_grammar,
    random_founder_set,
    random_mixed_grammar,
)


def run_exp1_balanced_percolation(seed: int = 101) -> Dict:
    """Exp 1: Universal Mushroom percolation collapse on balanced grammars."""
    rng = random.Random(seed)
    configs = [
        {"label": "L=7, l=4 (M_c=4.0)", "L": 7, "l": 4, "Ms": [1, 2, 3, 4, 5, 6, 8, 10, 12]},
        {"label": "L=8, l=4 (M_c=3.2)", "L": 8, "l": 4, "Ms": [1, 2, 3, 4, 5, 6, 8, 10]},
        {"label": "L=8, l=5 (M_c=8.0)", "L": 8, "l": 5, "Ms": [2, 4, 6, 8, 10, 12, 16, 20, 24]},
    ]
    n_trials = 80
    series = []
    for cfg in configs:
        L = cfg["L"]
        l = cfg["l"]
        mc = analytical_balanced_mushroom_threshold(L, l, alphabet_size=2)
        points = []
        for M in cfg["Ms"]:
            n_mush = 0
            core_fracs = []
            regen_fracs = []
            sizes = []
            for _ in range(n_trials):
                g = random_balanced_grammar(M, l, rng)
                f = random_founder_set(2, L, rng)
                res = compute_closure(g, f, max_strings=256, max_len=L, max_steps=60)
                if res.phase == "FINITE_MUSHROOM":
                    n_mush += 1
                core_fracs.append(len(res.autonomous_core) / max(1, len(res.nodes)))
                regen_fracs.append(len(res.founder_regenerated) / max(1, len(f)))
                sizes.append(len(res.nodes))
            points.append({
                "M": M,
                "d_bar": round(M / mc, 3),
                "p_mushroom": round(n_mush / n_trials, 4),
                "mean_core_frac": round(sum(core_fracs) / n_trials, 4),
                "mean_founder_regen": round(sum(regen_fracs) / n_trials, 4),
                "mean_closure_size": round(sum(sizes) / n_trials, 2),
            })
        series.append({"label": cfg["label"], "L": L, "l": l, "M_c": mc, "points": points})
    return {"n_trials": n_trials, "series": series}


def run_exp2_2d_phase_diagram(seed: int = 202) -> Dict:
    """Exp 2: Full 2D Phase Diagram (M vs p_expand) for mixed-length Kauffman grammars."""
    rng = random.Random(seed)
    Ms = [1, 2, 3, 4, 5, 6, 8, 10, 12]
    p_expands = [0.0, 0.15, 0.30, 0.45, 0.60, 0.75, 0.90, 1.0]
    n_trials = 40
    grid = []
    peak_finite_mushroom = {"p": -1.0, "M": 0, "p_expand": 0.0}

    for pe in p_expands:
        row = []
        for M in Ms:
            counts = {
                "DEAD_EGG": 0,
                "FINITE_MUSHROOM": 0,
                "PURE_JET": 0,
                "INFINITE_MUSHROOM": 0,
            }
            n_witness = 0
            red_sum = 0.0
            for _ in range(n_trials):
                g = random_mixed_grammar(
                    m_rules=M, lhs_len=3, p_expand=pe, rng=rng, delta=1, p_balanced=0.0
                )
                f = random_founder_set(2, 5, rng)
                res = compute_closure(g, f, max_strings=160, max_len=15, max_steps=30)
                counts[res.phase] += 1
                if res.self_embedding_witness is not None:
                    n_witness += 1
                red_sum += res.pathway_redundancy
            fracs = {k: round(v / n_trials, 4) for k, v in counts.items()}
            if fracs["FINITE_MUSHROOM"] > peak_finite_mushroom["p"]:
                peak_finite_mushroom = {
                    "p": fracs["FINITE_MUSHROOM"],
                    "M": M,
                    "p_expand": pe,
                }
            row.append({
                "M": M,
                "p_expand": pe,
                "fracs": fracs,
                "witness_frac": round(n_witness / n_trials, 4),
                "mean_redundancy": round(red_sum / n_trials, 3),
            })
        grid.append(row)

    return {
        "lhs_len": 3,
        "delta": 1,
        "founder_size": 2,
        "founder_len": 5,
        "n_trials": n_trials,
        "Ms": Ms,
        "p_expands": p_expands,
        "peak_finite_mushroom": peak_finite_mushroom,
        "grid": grid,
    }


def run_exp3_symbolic_raf_vs_caf(seed: int = 303) -> Dict:
    """Exp 3: Enzymatic Grammars — Symbolic RAF vs CAF Crystallization & Dormant RAF Gap."""
    rng = random.Random(seed)
    L = 6
    rule_len = 3
    Ms = [2, 4, 6, 8, 10, 12, 16, 20, 26, 32]
    n_trials = 60
    curves = []

    for enz_len in (4, 5, 6):
        pts = []
        peak_dormant = {"p": -1.0, "M": 0}
        for M in Ms:
            n_raf = 0
            n_caf = 0
            n_dormant = 0
            raf_sizes = []
            for _ in range(n_trials):
                g = random_mixed_grammar(
                    m_rules=M,
                    lhs_len=rule_len,
                    p_expand=0.0,
                    p_balanced=1.0,
                    rng=rng,
                    enzyme_len=enz_len,
                )
                food = random_founder_set(3, L, rng)
                # Build uncatalyzed universe reachable from food (exact finite state space on Sigma^L)
                uncat_g = Grammar(tuple(
                    type(r)(r.lhs, r.rhs, "") for r in g.rules
                ))
                univ_res = compute_closure(uncat_g, food, max_strings=64, max_len=L, max_steps=25)
                raf_mols, raf_rxns = max_symbolic_raf(g, food, univ_res.nodes)
                caf_mols, caf_rxns = max_symbolic_caf(g, food, univ_res.nodes)
                has_raf = len(raf_rxns) > 0
                has_caf = len(caf_rxns) > 0
                if has_raf:
                    n_raf += 1
                    raf_sizes.append(len(raf_mols))
                if has_caf:
                    n_caf += 1
                if has_raf and not has_caf:
                    n_dormant += 1
            p_dorm = round(n_dormant / n_trials, 4)
            if p_dorm > peak_dormant["p"]:
                peak_dormant = {"p": p_dorm, "M": M}
            pts.append({
                "M": M,
                "p_raf": round(n_raf / n_trials, 4),
                "p_caf": round(n_caf / n_trials, 4),
                "p_dormant_raf": p_dorm,
                "mean_raf_size": round(sum(raf_sizes) / max(1, len(raf_sizes)), 2),
            })
        curves.append({
            "enzyme_len": enz_len,
            "peak_dormant_raf": peak_dormant,
            "points": pts,
        })
    return {"L": L, "rule_len": rule_len, "food_size": 3, "n_trials": n_trials, "curves": curves}


def run_exp4_leaky_egg_invasion(seed: int = 404) -> Dict:
    """Exp 4: Single-string exogenous invasion of closed Eggs in enzymatic mixed grammars."""
    rng = random.Random(seed)
    Ms = [2, 4, 6, 8, 12, 16, 20, 28, 36]
    n_trials = 80
    points = []
    peak_leaky = {"p_cond": -1.0, "M": 0}

    for M in Ms:
        n_eggs = 0
        n_immune = 0
        n_switch = 0
        n_leaky = 0
        for _ in range(n_trials):
            g = random_mixed_grammar(
                m_rules=M,
                lhs_len=3,
                p_expand=0.55,
                p_balanced=0.0,
                rng=rng,
                delta=1,
                enzyme_len=4,
            )
            founder = random_founder_set(2, 5, rng)
            base = compute_closure(g, founder, max_strings=160, max_len=15, max_steps=30)
            if base.truncated:
                continue  # Already unbounded before invasion
            n_eggs += 1
            # Draw a random exogenous invader string of length 5 outside the egg
            invader = "".join(rng.choice("01") for _ in range(5))
            tries = 0
            while invader in base.nodes and tries < 20:
                invader = "".join(rng.choice("01") for _ in range(5))
                tries += 1
            outcome, _ = probe_leaky_egg_invasion(
                g, base.nodes, invader, max_strings=160, max_len=15, max_steps=30
            )
            if outcome == "IMMUNE":
                n_immune += 1
            elif outcome == "SWITCHING":
                n_switch += 1
            else:
                n_leaky += 1
        p_egg = round(n_eggs / n_trials, 4)
        p_imm = round(n_immune / max(1, n_eggs), 4)
        p_sw = round(n_switch / max(1, n_eggs), 4)
        p_lk = round(n_leaky / max(1, n_eggs), 4)
        if n_eggs >= 5 and p_lk > peak_leaky["p_cond"]:
            peak_leaky = {"p_cond": p_lk, "M": M}
        points.append({
            "M": M,
            "n_eggs": n_eggs,
            "p_base_egg": p_egg,
            "p_immune_given_egg": p_imm,
            "p_switching_given_egg": p_sw,
            "p_leaky_given_egg": p_lk,
        })
    return {
        "lhs_len": 3,
        "p_expand": 0.55,
        "enzyme_len": 4,
        "n_trials": n_trials,
        "peak_leaky": peak_leaky,
        "points": points,
    }


# ---------------------------------------------------------------------------
# Pure-SVG Publication-Grade Figure Generators
# ---------------------------------------------------------------------------

def _rgb_blend(c1: Tuple[int, int, int], c2: Tuple[int, int, int], t: float) -> str:
    t = max(0.0, min(1.0, t))
    r = int(round(c1[0] * (1 - t) + c2[0] * t))
    g = int(round(c1[1] * (1 - t) + c2[1] * t))
    b = int(round(c1[2] * (1 - t) + c2[2] * t))
    return f"rgb({r},{g},{b})"


def write_svg_phase_diagram(exp1: Dict, exp2: Dict, out_path: str) -> None:
    """Create 2-panel SVG: (A) Balanced Mushroom Data Collapse, (B) 2D Phase Atlas."""
    W, H = 1040, 460
    lines: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        '<rect width="100%" height="100%" fill="#0f172a"/>',
        '<style>'
        'text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; fill: #e2e8f0; }'
        '.title { font-size: 15px; font-weight: 700; }'
        '.sub { font-size: 11px; fill: #94a3b8; }'
        '.axis { font-size: 11px; fill: #cbd5e1; }'
        '.tick { font-size: 10px; fill: #94a3b8; }'
        '.cell { font-size: 9px; font-weight: 600; fill: #0f172a; }'
        '</style>',
        '<text x="24" y="28" class="title">Kauffman Random Grammars: Exact Mushroom Percolation &amp; 2D Egg–Jet–Mushroom Phase Atlas</text>',
        '<text x="24" y="45" class="sub">Pure-Python exact Tarjan SCC &amp; closure classification (Origins of Order, Ch. 10)</text>',
    ]

    # --- Panel A: Universal Mushroom Percolation Collapse ---
    px0, py0, pw, ph = 68, 86, 405, 305
    lines.append(f'<rect x="{px0}" y="{py0}" width="{pw}" height="{ph}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{px0}" y="{py0 - 12}" class="axis" font-weight="700">(A) Balanced Mushroom Collapse: d̄ = M / M_c = M(L−l+1)2⁻ˡ</text>')

    max_d = 3.2
    # Grid lines
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = py0 + ph - yv * ph
        lines.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0 + pw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{px0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.2f}</text>')
    for xv in [0.0, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0]:
        xx = px0 + (xv / max_d) * pw
        lines.append(f'<line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0 + ph}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{py0 + ph + 15}" text-anchor="middle" class="tick">{xv:.1f}</text>')

    # Critical line d_bar = 1.0
    xc = px0 + (1.0 / max_d) * pw
    lines.append(f'<line x1="{xc:.1f}" y1="{py0}" x2="{xc:.1f}" y2="{py0 + ph}" stroke="#f59e0b" stroke-width="2" stroke-dasharray="6,4"/>')
    lines.append(f'<text x="{xc + 6:.1f}" y="{py0 + 18}" class="tick" fill="#fbbf24">Theory: d̄ = 1</text>')

    palette = ["#38bdf8", "#34d399", "#c084fc"]
    for idx, ser in enumerate(exp1["series"]):
        col = palette[idx % len(palette)]
        pts_svg = []
        for pt in ser["points"]:
            if pt["d_bar"] > max_d:
                continue
            xx = px0 + (pt["d_bar"] / max_d) * pw
            yy = py0 + ph - pt["p_mushroom"] * ph
            pts_svg.append(f"{xx:.1f},{yy:.1f}")
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.5" points="{" ".join(pts_svg)}"/>')
        for pt in ser["points"]:
            if pt["d_bar"] > max_d:
                continue
            xx = px0 + (pt["d_bar"] / max_d) * pw
            yy = py0 + ph - pt["p_mushroom"] * ph
            lines.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.5" fill="{col}"/>')
        ly = py0 + ph - 58 + idx * 17
        lines.append(f'<line x1="{px0 + 215}" y1="{ly - 3}" x2="{px0 + 235}" y2="{ly - 3}" stroke="{col}" stroke-width="2.5"/>')
        lines.append(f'<text x="{px0 + 242}" y="{ly}" class="tick">{ser["label"]}</text>')

    lines.append(f'<text x="{px0 + pw / 2:.1f}" y="{py0 + ph + 38}" text-anchor="middle" class="axis">Dimensionless Branching Ratio d̄ = M / M_c</text>')
    lines.append(f'<text x="20" y="{py0 + ph / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 20 {py0 + ph / 2:.1f})">P(Finite Mushroom SCC)</text>')

    # --- Panel B: 2D Phase Diagram Heatmap (Dominant Phase + Finite Mushroom Ridge) ---
    qx0, qy0, qw, qh = 545, 86, 460, 305
    lines.append(f'<rect x="{qx0}" y="{qy0}" width="{qw}" height="{qh}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{qx0}" y="{qy0 - 12}" class="axis" font-weight="700">(B) 2D Mixed-Length Phase Diagram (l_L=3, Δ=±1): Dominant Phase &amp; P(Fin. Mush)</text>')

    Ms = exp2["Ms"]
    pes = exp2["p_expands"]
    n_cols = len(Ms)
    n_rows = len(pes)
    cw = qw / n_cols
    ch = qh / n_rows

    phase_colors = {
        "DEAD_EGG": (51, 65, 85),           # Slate
        "FINITE_MUSHROOM": (16, 185, 129),  # Emerald
        "PURE_JET": (245, 158, 11),         # Amber
        "INFINITE_MUSHROOM": (168, 85, 247),# Purple
    }

    for r_idx, row in enumerate(exp2["grid"]):
        # Draw p_expand=1.0 at top, 0.0 at bottom
        y_cell = qy0 + (n_rows - 1 - r_idx) * ch
        pe = pes[r_idx]
        lines.append(f'<text x="{qx0 - 8}" y="{y_cell + ch / 2 + 3:.1f}" text-anchor="end" class="tick">{pe:.2f}</text>')
        for c_idx, cell in enumerate(row):
            x_cell = qx0 + c_idx * cw
            fr = cell["fracs"]
            # Blended RGB color weighted by exact phase probabilities!
            rr = sum(fr[k] * phase_colors[k][0] for k in phase_colors)
            gg = sum(fr[k] * phase_colors[k][1] for k in phase_colors)
            bb = sum(fr[k] * phase_colors[k][2] for k in phase_colors)
            fill = f"rgb({int(rr)},{int(gg)},{int(bb)})"
            fm = fr["FINITE_MUSHROOM"]
            stroke = "#ecfdf5" if fm >= 0.25 else "#0f172a"
            sw = "2" if fm >= 0.25 else "1"
            lines.append(
                f'<rect x="{x_cell + 1:.1f}" y="{y_cell + 1:.1f}" width="{cw - 2:.1f}" height="{ch - 2:.1f}" '
                f'fill="{fill}" stroke="{stroke}" stroke-width="{sw}" rx="3"/>'
            )
            # Label with dominant abbreviation + finite mushroom % if >= 10%
            dom = max(fr, key=fr.get)
            abbr = {"DEAD_EGG": "E", "FINITE_MUSHROOM": "FM", "PURE_JET": "J", "INFINITE_MUSHROOM": "IM"}[dom]
            txt = f"{abbr}" if fm < 0.10 else f"{abbr}·{int(round(fm * 100))}%"
            lines.append(
                f'<text x="{x_cell + cw / 2:.1f}" y="{y_cell + ch / 2 + 3:.1f}" '
                f'text-anchor="middle" font-size="9" font-weight="700" fill="#f8fafc">{txt}</text>'
            )

    for c_idx, M in enumerate(Ms):
        x_cell = qx0 + c_idx * cw + cw / 2
        lines.append(f'<text x="{x_cell:.1f}" y="{qy0 + qh + 15}" text-anchor="middle" class="tick">{M}</text>')

    lines.append(f'<text x="{qx0 + qw / 2:.1f}" y="{qy0 + qh + 38}" text-anchor="middle" class="axis">Grammar Size M (number of rules)</text>')
    lines.append(f'<text x="502" y="{qy0 + qh / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 502 {qy0 + qh / 2:.1f})">Expansion Probability p_expand</text>')

    # Legend at bottom
    leg_items = [
        ("Dead Egg (E)", "rgb(51,65,85)"),
        ("Finite Mushroom (FM)", "rgb(16,185,129)"),
        ("Pure Jet (J)", "rgb(245,158,11)"),
        ("Infinite Mushroom (IM)", "rgb(168,85,247)"),
    ]
    lx = 545
    for name, col in leg_items:
        lines.append(f'<rect x="{lx}" y="442" width="10" height="10" fill="{col}" rx="2"/>')
        lines.append(f'<text x="{lx + 14}" y="451" class="tick">{name}</text>')
        lx += 120

    lines.append("</svg>")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))


def write_svg_catalytic_and_leaky(exp3: Dict, exp4: Dict, out_path: str) -> None:
    """Create 2-panel SVG: (A) Symbolic RAF vs CAF & Dormant Gap, (B) Leaky-Egg Invasion."""
    W, H = 1040, 445
    lines: List[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">',
        '<rect width="100%" height="100%" fill="#0f172a"/>',
        '<style>'
        'text { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; fill: #e2e8f0; }'
        '.title { font-size: 15px; font-weight: 700; }'
        '.sub { font-size: 11px; fill: #94a3b8; }'
        '.axis { font-size: 11px; fill: #cbd5e1; }'
        '.tick { font-size: 10px; fill: #94a3b8; }'
        '</style>',
        '<text x="24" y="28" class="title">Enzymatic Random Grammars: Symbolic RAF Crystallization &amp; Leaky-Egg Invasion</text>',
        '<text x="24" y="45" class="sub">Uniting Kauffman Ch. 7 (RAF) &amp; Ch. 10 (Random Grammars): dormant autocatalytic cores &amp; single-string ignition</text>',
    ]

    # --- Panel A: Symbolic RAF vs CAF (enzyme_len = 4) ---
    px0, py0, pw, ph = 68, 86, 420, 290
    lines.append(f'<rect x="{px0}" y="{py0}" width="{pw}" height="{ph}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{px0}" y="{py0 - 12}" class="axis" font-weight="700">(A) Symbolic RAF vs CAF Crystallization (L=6, l=3, enzyme l_E=6)</text>')

    curve = [c for c in exp3["curves"] if c["enzyme_len"] == 6][0]
    pts = curve["points"]
    max_m = max(p["M"] for p in pts)

    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = py0 + ph - yv * ph
        lines.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0 + pw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{px0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.2f}</text>')
    for mv in [0, 8, 16, 24, 32]:
        xx = px0 + (mv / max_m) * pw
        lines.append(f'<line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0 + ph}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{py0 + ph + 15}" text-anchor="middle" class="tick">{mv}</text>')

    # Shaded Dormant RAF area between RAF and CAF
    poly_top = [f"{px0 + (p['M'] / max_m) * pw:.1f},{py0 + ph - p['p_raf'] * ph:.1f}" for p in pts]
    poly_bot = [f"{px0 + (p['M'] / max_m) * pw:.1f},{py0 + ph - p['p_caf'] * ph:.1f}" for p in reversed(pts)]
    lines.append(f'<polygon fill="rgba(245, 158, 11, 0.22)" points="{" ".join(poly_top + poly_bot)}"/>')

    for key, col, label in [
        ("p_raf", "#34d399", "P(Symbolic RAF ≠ ∅)"),
        ("p_caf", "#38bdf8", "P(Symbolic CAF ≠ ∅)"),
        ("p_dormant_raf", "#f59e0b", "P(Dormant RAF: RAF≠∅, CAF=∅)"),
    ]:
        pstr = " ".join(
            f"{px0 + (p['M'] / max_m) * pw:.1f},{py0 + ph - p[key] * ph:.1f}" for p in pts
        )
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.5" points="{pstr}"/>')
        for p in pts:
            xx = px0 + (p["M"] / max_m) * pw
            yy = py0 + ph - p[key] * ph
            lines.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.2" fill="{col}"/>')

    for idx, (col, label) in enumerate([
        ("#34d399", "P(Symbolic RAF ≠ ∅)"),
        ("#38bdf8", "P(Symbolic CAF ≠ ∅)"),
        ("#f59e0b", "Dormant RAF (latent Mushroom)"),
    ]):
        ly = py0 + 22 + idx * 17
        lines.append(f'<line x1="{px0 + 14}" y1="{ly - 3}" x2="{px0 + 34}" y2="{ly - 3}" stroke="{col}" stroke-width="2.5"/>')
        lines.append(f'<text x="{px0 + 40}" y="{ly}" class="tick">{label}</text>')

    lines.append(f'<text x="{px0 + pw / 2:.1f}" y="{py0 + ph + 38}" text-anchor="middle" class="axis">Grammar Size M</text>')
    lines.append(f'<text x="20" y="{py0 + ph / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 20 {py0 + ph / 2:.1f})">Probability</text>')

    # --- Panel B: Leaky-Egg Invasion Outcomes ---
    qx0, qy0, qw, qh = 560, 86, 445, 290
    lines.append(f'<rect x="{qx0}" y="{qy0}" width="{qw}" height="{qh}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{qx0}" y="{qy0 - 12}" class="axis" font-weight="700">(B) Single-Invader Response of Closed Eggs (l_L=3, p_exp=0.55, l_E=4)</text>')

    e4pts = [p for p in exp4["points"] if p["n_eggs"] > 0]
    max_m4 = max(p["M"] for p in e4pts)

    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = qy0 + qh - yv * qh
        lines.append(f'<line x1="{qx0}" y1="{yy:.1f}" x2="{qx0 + qw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{qx0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.2f}</text>')
    for mv in [0, 8, 16, 24, 32, 36]:
        xx = qx0 + (mv / max_m4) * qw
        lines.append(f'<line x1="{xx:.1f}" y1="{qy0}" x2="{xx:.1f}" y2="{qy0 + qh}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{qy0 + qh + 15}" text-anchor="middle" class="tick">{mv}</text>')

    for key, col, dash in [
        ("p_immune_given_egg", "#94a3b8", ""),
        ("p_switching_given_egg", "#38bdf8", ""),
        ("p_leaky_given_egg", "#f43f5e", ""),
        ("p_base_egg", "#a78bfa", "5,4"),
    ]:
        pstr = " ".join(
            f"{qx0 + (p['M'] / max_m4) * qw:.1f},{qy0 + qh - p[key] * qh:.1f}" for p in e4pts
        )
        da = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.5"{da} points="{pstr}"/>')
        for p in e4pts:
            xx = qx0 + (p["M"] / max_m4) * qw
            yy = qy0 + qh - p[key] * qh
            lines.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.2" fill="{col}"/>')

    for idx, (col, label, dash) in enumerate([
        ("#94a3b8", "Immune Egg | Egg", ""),
        ("#38bdf8", "Finite Switch | Egg", ""),
        ("#f43f5e", "Leaky Ignition → ∞ | Egg", ""),
        ("#a78bfa", "Base P(Closed Egg)", "5,4"),
    ]):
        ly = qy0 + 22 + idx * 17
        da = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<line x1="{qx0 + qw - 185}" y1="{ly - 3}" x2="{qx0 + qw - 165}" y2="{ly - 3}" stroke="{col}" stroke-width="2.5"{da}/>')
        lines.append(f'<text x="{qx0 + qw - 159}" y="{ly}" class="tick">{label}</text>')

    lines.append(f'<text x="{qx0 + qw / 2:.1f}" y="{qy0 + qh + 38}" text-anchor="middle" class="axis">Grammar Size M</text>')
    lines.append(f'<text x="514" y="{qy0 + qh / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 514 {qy0 + qh / 2:.1f})">Conditional / Base Probability</text>')

    lines.append("</svg>")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))


def main() -> None:
    t0 = time.perf_counter()
    print("Running Exp 1: Balanced Grammar Mushroom Percolation Collapse...")
    exp1 = run_exp1_balanced_percolation()
    print("Running Exp 2: 2D Mixed-Length Egg-Jet-Mushroom Phase Diagram...")
    exp2 = run_exp2_2d_phase_diagram()
    print("Running Exp 3: Enzymatic Grammars — Symbolic RAF vs CAF & Dormant Gap...")
    exp3 = run_exp3_symbolic_raf_vs_caf()
    print("Running Exp 4: Exogenous String Invasion & Leaky-Egg Sensitivity...")
    exp4 = run_exp4_leaky_egg_invasion()
    dt = round(time.perf_counter() - t0, 3)

    results = {
        "runtime_sec": dt,
        "exp1_balanced_percolation": exp1,
        "exp2_2d_phase_diagram": exp2,
        "exp3_symbolic_raf_vs_caf": exp3,
        "exp4_leaky_egg_invasion": exp4,
    }

    res_dir = os.path.join(ROOT, "results")
    fig_dir = os.path.join(res_dir, "figures")
    os.makedirs(fig_dir, exist_ok=True)

    json_path = os.path.join(res_dir, "experiment_results.json")
    with open(json_path, "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)

    svg1 = os.path.join(fig_dir, "phase_diagram_egg_jet_mushroom.svg")
    svg2 = os.path.join(fig_dir, "catalytic_ignition_and_leaky_eggs.svg")
    write_svg_phase_diagram(exp1, exp2, svg1)
    write_svg_catalytic_and_leaky(exp3, exp4, svg2)

    print(f"\nCompleted all 4 experiments in {dt:.3f}s.")
    print(f"Peak Finite Mushroom Ridge (Exp 2): {exp2['peak_finite_mushroom']}")
    for c in exp3["curves"]:
        print(f"Peak Dormant Symbolic RAF (l_E={c['enzyme_len']}): {c['peak_dormant_raf']}")
    print(f"Peak Leaky-Egg Conditional Ignition (Exp 4): {exp4['peak_leaky']}")


if __name__ == "__main__":
    main()
