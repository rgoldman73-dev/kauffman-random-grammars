"""Deep Experiments (Exp 5, 6, 7) & SVG Figures for Kauffman Random Grammars.

  Exp 5A: Inhibitory Self-Braking Jets & Finite Mushroom Amplification (p_inhibit sweep)
  Exp 5B: Non-Monotonic Mutual Repression & Bistable Symbolic Cell Types
  Exp 6:  Higher-Order Self-Encoding Grammars — Spontaneous Rule-Space Bootstrapping
  Exp 7:  Symbolic Assembly Depth x Pathway Redundancy Phase Signature (Assembly Theory test)

Outputs:
  results/deep_experiment_results.json
  results/figures/inhibitory_self_braking_and_bistability.svg
  results/figures/self_encoding_and_assembly_signature.svg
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

from extended_grammars import (
    SelfEncodingCodec,
    compute_assembly_signature,
    compute_inhibitory_closure,
    compute_self_encoding_closure,
    random_inhibitory_grammar,
)
from random_grammars import compute_closure, random_founder_set, random_mixed_grammar


def run_exp5_inhibitory_dynamics(seed: int = 505) -> Dict:
    """Exp 5A (Self-Braking Jets & Finite Mushroom Amplification) + Exp 5B (Bistability)."""
    rng = random.Random(seed)
    p_inhs = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 1.0]
    n_trials = 80
    sweep = []
    peak_fm = {"p_fm": -1.0, "p_inhibit": 0.0}
    peak_self_brake = {"p_sb": -1.0, "p_inhibit": 0.0}

    for pi in p_inhs:
        counts = {"DEAD_EGG": 0, "FINITE_MUSHROOM": 0, "PURE_JET": 0, "INFINITE_MUSHROOM": 0}
        n_sb = 0
        n_unbounded_base = 0
        n_rescued_to_finite = 0
        n_rescued_to_fm = 0
        for _ in range(n_trials):
            g = random_inhibitory_grammar(
                m_rules=8,
                lhs_len=3,
                p_expand=0.65,
                p_inhibit=pi,
                inhibitor_len=4,
                rng=rng,
                delta=1,
            )
            founder = random_founder_set(2, 5, rng)
            base = compute_closure(g.to_uninhibited(), founder, max_strings=140, max_len=14, max_steps=25)
            res = compute_inhibitory_closure(g, founder, max_strings=140, max_len=14, max_steps=25)
            counts[res.phase] += 1
            if res.self_braked:
                n_sb += 1
            if base.truncated:
                n_unbounded_base += 1
                if not res.truncated:
                    n_rescued_to_finite += 1
                    if res.phase == "FINITE_MUSHROOM":
                        n_rescued_to_fm += 1

        p_fm = round(counts["FINITE_MUSHROOM"] / n_trials, 4)
        p_sb = round(n_sb / n_trials, 4)
        if p_fm > peak_fm["p_fm"]:
            peak_fm = {"p_fm": p_fm, "p_inhibit": pi}
        if p_sb > peak_self_brake["p_sb"]:
            peak_self_brake = {"p_sb": p_sb, "p_inhibit": pi}

        sweep.append({
            "p_inhibit": pi,
            "p_dead_egg": round(counts["DEAD_EGG"] / n_trials, 4),
            "p_finite_mushroom": p_fm,
            "p_pure_jet": round(counts["PURE_JET"] / n_trials, 4),
            "p_infinite_mushroom": round(counts["INFINITE_MUSHROOM"] / n_trials, 4),
            "p_unbounded": round((counts["PURE_JET"] + counts["INFINITE_MUSHROOM"]) / n_trials, 4),
            "p_self_braked": p_sb,
            "rescue_rate_given_unbounded": round(n_rescued_to_finite / max(1, n_unbounded_base), 4),
            "rescue_to_fm_rate": round(n_rescued_to_fm / max(1, n_unbounded_base), 4),
        })

    # Exp 5B: Non-Monotonic Interference & Bistable Symbolic Cell Types across p_inhibit
    bistab_sweep = []
    n_bistab_trials = 100
    for pi in [0.0, 0.25, 0.5, 0.75, 1.0]:
        n_non_mono = 0
        n_bistable = 0
        mean_suppressed = 0.0
        for _ in range(n_bistab_trials):
            g = random_inhibitory_grammar(
                m_rules=10,
                lhs_len=3,
                p_expand=0.0,  # balanced via custom override below
                p_inhibit=pi,
                inhibitor_len=4,
                rng=rng,
                delta=0,
                enzyme_len=4,
            )
            food = random_founder_set(2, 6, rng)
            # Pick 2 distinct 6-bit triggers outside food
            trigs = []
            while len(trigs) < 2:
                z = "".join(rng.choice("01") for _ in range(6))
                if z not in food and z not in trigs:
                    trigs.append(z)
            z1, z2 = trigs
            s1 = compute_inhibitory_closure(g, food + [z1], max_strings=64, max_len=6, max_steps=20).nodes
            s2 = compute_inhibitory_closure(g, food + [z2], max_strings=64, max_len=6, max_steps=20).nodes
            s12 = compute_inhibitory_closure(g, food + [z1, z2], max_strings=64, max_len=6, max_steps=20).nodes
            suppressed = (s1 | s2) - s12
            if suppressed:
                n_non_mono += 1
                mean_suppressed += len(suppressed)
            # Incompatible Symbolic Cell Types: each trigger creates unique strings AND union suppresses some
            uniq1 = s1 - (s2 | {z1})
            uniq2 = s2 - (s1 | {z2})
            if suppressed and uniq1 and uniq2:
                n_bistable += 1

        bistab_sweep.append({
            "p_inhibit": pi,
            "p_non_monotonic_interference": round(n_non_mono / n_bistab_trials, 4),
            "p_bistable_cell_types": round(n_bistable / n_bistab_trials, 4),
            "mean_suppressed_strings": round(mean_suppressed / n_bistab_trials, 3),
        })

    return {
        "exp5a_self_braking_sweep": {
            "M": 8,
            "lhs_len": 3,
            "p_expand": 0.65,
            "inhibitor_len": 4,
            "n_trials": n_trials,
            "peak_finite_mushroom": peak_fm,
            "peak_self_braked": peak_self_brake,
            "points": sweep,
        },
        "exp5b_bistability_sweep": {
            "M": 10,
            "L": 6,
            "lhs_len": 3,
            "enzyme_len": 4,
            "inhibitor_len": 4,
            "n_trials": n_bistab_trials,
            "points": bistab_sweep,
        },
    }


def run_exp6_self_encoding_bootstrapping(seed: int = 606) -> Dict:
    """Exp 6: Higher-Order Self-Encoding Grammars (Zero External Rules)."""
    rng = random.Random(seed)
    configs = [
        {
            "label": "Promoter '11', l=2 (L=8)",
            "codec": SelfEncodingCodec(promoter="11", lhs_len=2, allow_length_change=False),
            "L": 8,
            "seed_sizes": [1, 2, 3, 4, 5, 6, 8, 10],
        },
        {
            "label": "Promoter '110', l=3 (L=10)",
            "codec": SelfEncodingCodec(promoter="110", lhs_len=3, allow_length_change=False),
            "L": 10,
            "seed_sizes": [1, 2, 3, 4, 6, 8, 10, 14],
        },
    ]
    n_trials = 60
    series = []

    for cfg in configs:
        codec = cfg["codec"]
        L = cfg["L"]
        pts = []
        for s_sz in cfg["seed_sizes"]:
            init_r = []
            inv_r = []
            fin_r = []
            amp_r = []
            n_inv_any = 0
            n_quine = 0
            sizes = []
            for _ in range(n_trials):
                seed_pool = random_founder_set(s_sz, L, rng)
                res = compute_self_encoding_closure(
                    codec, seed_pool, max_strings=256, max_len=L, max_steps=20
                )
                n0 = len(res.initial_rules)
                ni = len(res.invented_rules)
                nf = len(res.final_rules)
                init_r.append(n0)
                inv_r.append(ni)
                fin_r.append(nf)
                if n0 > 0:
                    amp_r.append(nf / n0)
                if ni > 0:
                    n_inv_any += 1
                if len(res.quine_core) > 0:
                    n_quine += 1
                sizes.append(len(res.nodes))

            pts.append({
                "seed_size": s_sz,
                "mean_initial_rules": round(sum(init_r) / n_trials, 3),
                "mean_invented_rules": round(sum(inv_r) / n_trials, 3),
                "mean_final_rules": round(sum(fin_r) / n_trials, 3),
                "mean_rule_amplification": round(sum(amp_r) / max(1, len(amp_r)), 3),
                "p_spontaneous_invention": round(n_inv_any / n_trials, 4),
                "p_quine_core": round(n_quine / n_trials, 4),
                "mean_pool_size": round(sum(sizes) / n_trials, 2),
            })
        series.append({"label": cfg["label"], "L": L, "points": pts})

    return {"n_trials": n_trials, "series": series}


def run_exp7_assembly_signature(seed: int = 707) -> Dict:
    """Exp 7: Symbolic Assembly Depth x Pathway Redundancy across all 4 Kauffman Phases."""
    rng = random.Random(seed)
    # Sample diverse mixed-length grammars covering all 4 phases cleanly
    phase_buckets: Dict[str, List[Dict]] = {
        "DEAD_EGG": [],
        "FINITE_MUSHROOM": [],
        "PURE_JET": [],
        "INFINITE_MUSHROOM": [],
    }
    param_pairs = [
        (3, 0.0), (6, 0.0),
        (6, 0.25), (8, 0.30), (10, 0.30), (12, 0.25),
        (4, 0.55), (6, 0.55), (8, 0.55),
        (4, 0.85), (6, 1.0), (8, 1.0),
    ]
    trials_per_pair = 60
    scatter_points: List[Dict] = []

    for M, pe in param_pairs:
        for _ in range(trials_per_pair):
            g = random_mixed_grammar(m_rules=M, lhs_len=3, p_expand=pe, rng=rng, delta=1)
            f = random_founder_set(2, 5, rng)
            res = compute_closure(g, f, max_strings=160, max_len=15, max_steps=25)
            sig = compute_assembly_signature(res)
            if sig.n_derived == 0:
                continue
            rec = {
                "phase": sig.phase,
                "n_derived": sig.n_derived,
                "max_depth": sig.max_assembly_depth,
                "mean_depth": sig.mean_assembly_depth,
                "mean_in_deg": sig.mean_in_degree,
                "mean_log2_paths": sig.mean_log2_dag_paths,
                "feedback_frac": sig.feedback_fraction,
                "complexity_prod": sig.assembly_complexity_product,
            }
            phase_buckets[sig.phase].append(rec)
            scatter_points.append(rec)

    summary = {}
    for phase, items in phase_buckets.items():
        n = len(items)
        if n == 0:
            summary[phase] = {"count": 0}
            continue
        summary[phase] = {
            "count": n,
            "mean_max_depth": round(sum(x["max_depth"] for x in items) / n, 3),
            "mean_depth": round(sum(x["mean_depth"] for x in items) / n, 3),
            "mean_in_degree": round(sum(x["mean_in_deg"] for x in items) / n, 3),
            "mean_log2_dag_paths": round(sum(x["mean_log2_paths"] for x in items) / n, 3),
            "mean_feedback_frac": round(sum(x["feedback_frac"] for x in items) / n, 3),
            "mean_complexity_prod": round(sum(x["complexity_prod"] for x in items) / n, 3),
        }

    # Subsample scatter points deterministically for SVG plotting (up to 80 per phase)
    plot_pts = []
    for phase, items in phase_buckets.items():
        plot_pts.extend(items[:70])

    return {
        "total_nonempty_closures": len(scatter_points),
        "summary_by_phase": summary,
        "plot_sample": plot_pts,
    }


# ---------------------------------------------------------------------------
# Pure-SVG Publication-Grade Figure Generators
# ---------------------------------------------------------------------------

def write_svg_inhibitory(exp5: Dict, out_path: str) -> None:
    """2-panel SVG: (A) Self-Braking Jets & Finite Mushroom Amplification, (B) Bistability."""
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
        '<text x="24" y="28" class="title">Inhibitory Random Grammars: Self-Braking Jets &amp; Bistable Symbolic Cell Types</text>',
        '<text x="24" y="45" class="sub">Adding repressor motifs breaks monotonicity — taming runaway Jets into Finite Mushrooms and creating incompatible cell fates</text>',
    ]

    # --- Panel A: Self-Braking Sweep ---
    px0, py0, pw, ph = 68, 86, 440, 290
    lines.append(f'<rect x="{px0}" y="{py0}" width="{pw}" height="{ph}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{px0}" y="{py0 - 12}" class="axis" font-weight="700">(A) Self-Braking Sweep (M=8, p_expand=0.65, l_H=4)</text>')

    pts = exp5["exp5a_self_braking_sweep"]["points"]
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = py0 + ph - yv * ph
        lines.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0 + pw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{px0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.2f}</text>')
    for xv in [0.0, 0.2, 0.4, 0.6, 0.8, 1.0]:
        xx = px0 + xv * pw
        lines.append(f'<line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0 + ph}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{py0 + ph + 15}" text-anchor="middle" class="tick">{xv:.1f}</text>')

    curves_a = [
        ("p_unbounded", "#f43f5e", "Unbounded (Jet / Inf Mush)"),
        ("p_self_braked", "#f59e0b", "Self-Braked Homeostasis"),
        ("p_finite_mushroom", "#10b981", "Finite Mushroom (Amplified!)"),
        ("p_dead_egg", "#94a3b8", "Dead Egg"),
    ]
    for key, col, _ in curves_a:
        pstr = " ".join(f"{px0 + p['p_inhibit'] * pw:.1f},{py0 + ph - p[key] * ph:.1f}" for p in pts)
        lines.append(f'<polyline fill="none" stroke="{col}" stroke-width="2.5" points="{pstr}"/>')
        for p in pts:
            xx = px0 + p["p_inhibit"] * pw
            yy = py0 + ph - p[key] * ph
            lines.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.2" fill="{col}"/>')

    for idx, (_, col, label) in enumerate(curves_a):
        ly = py0 + 22 + idx * 17
        lines.append(f'<line x1="{px0 + pw - 195}" y1="{ly - 3}" x2="{px0 + pw - 175}" y2="{ly - 3}" stroke="{col}" stroke-width="2.5"/>')
        lines.append(f'<text x="{px0 + pw - 169}" y="{ly}" class="tick">{label}</text>')

    lines.append(f'<text x="{px0 + pw / 2:.1f}" y="{py0 + ph + 38}" text-anchor="middle" class="axis">Rule Inhibition Probability p_inhibit</text>')
    lines.append(f'<text x="20" y="{py0 + ph / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 20 {py0 + ph / 2:.1f})">Fraction of Grammars</text>')

    # --- Panel B: Non-Monotonic Interference & Bistable Cell Types ---
    qx0, qy0, qw, qh = 575, 86, 430, 290
    lines.append(f'<rect x="{qx0}" y="{qy0}" width="{qw}" height="{qh}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{qx0}" y="{qy0 - 12}" class="axis" font-weight="700">(B) Non-Monotonic Interference &amp; Bistable Symbolic Cell Types</text>')

    bpts = exp5["exp5b_bistability_sweep"]["points"]
    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = qy0 + qh - yv * qh
        lines.append(f'<line x1="{qx0}" y1="{yy:.1f}" x2="{qx0 + qw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{qx0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.2f}</text>')

    bar_group_w = qw / len(bpts)
    for idx, bp in enumerate(bpts):
        gx = qx0 + idx * bar_group_w + bar_group_w * 0.16
        bw = bar_group_w * 0.30
        h1 = bp["p_non_monotonic_interference"] * qh
        h2 = bp["p_bistable_cell_types"] * qh
        lines.append(f'<rect x="{gx:.1f}" y="{qy0 + qh - h1:.1f}" width="{bw:.1f}" height="{h1:.1f}" fill="#38bdf8" rx="3"/>')
        lines.append(f'<rect x="{gx + bw + 4:.1f}" y="{qy0 + qh - h2:.1f}" width="{bw:.1f}" height="{h2:.1f}" fill="#c084fc" rx="3"/>')
        lines.append(f'<text x="{gx + bw / 2:.1f}" y="{qy0 + qh - h1 - 5:.1f}" text-anchor="middle" class="tick">{int(round(bp["p_non_monotonic_interference"]*100))}%</text>')
        lines.append(f'<text x="{gx + bw + 4 + bw / 2:.1f}" y="{qy0 + qh - h2 - 5:.1f}" text-anchor="middle" class="tick">{int(round(bp["p_bistable_cell_types"]*100))}%</text>')
        lines.append(f'<text x="{qx0 + (idx + 0.5) * bar_group_w:.1f}" y="{qy0 + qh + 15}" text-anchor="middle" class="tick">{bp["p_inhibit"]:.2f}</text>')

    lines.append(f'<rect x="{qx0 + 16}" y="{qy0 + 14}" width="10" height="10" fill="#38bdf8" rx="2"/>')
    lines.append(f'<text x="{qx0 + 32}" y="{qy0 + 23}" class="tick">Non-Monotonic Suppression (S₁∪S₂ ⊄ S₁₂)</text>')
    lines.append(f'<rect x="{qx0 + 16}" y="{qy0 + 32}" width="10" height="10" fill="#c084fc" rx="2"/>')
    lines.append(f'<text x="{qx0 + 32}" y="{qy0 + 41}" class="tick">Incompatible Bistable Cell Types (S₁ ≠ S₂)</text>')

    lines.append(f'<text x="{qx0 + qw / 2:.1f}" y="{qy0 + qh + 38}" text-anchor="middle" class="axis">Rule Inhibition Probability p_inhibit</text>')
    lines.append(f'<text x="530" y="{qy0 + qh / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 530 {qy0 + qh / 2:.1f})">Probability</text>')

    lines.append("</svg>")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))


def write_svg_self_encoding_and_assembly(exp6: Dict, exp7: Dict, out_path: str) -> None:
    """2-panel SVG: (A) Self-Encoding Rule Bootstrapping, (B) Assembly Depth x Redundancy."""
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
        '<text x="24" y="28" class="title">Self-Encoding Grammars ("Strings-as-Rules") &amp; Assembly-Theory Phase Signatures</text>',
        '<text x="24" y="45" class="sub">Zero-external-grammar spontaneous rule invention (Exp 6) &amp; Assembly Depth × Pathway Redundancy phase separation (Exp 7)</text>',
    ]

    # --- Panel A: Self-Encoding Bootstrapping ---
    px0, py0, pw, ph = 68, 86, 425, 290
    lines.append(f'<rect x="{px0}" y="{py0}" width="{pw}" height="{ph}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{px0}" y="{py0 - 12}" class="axis" font-weight="700">(A) Self-Encoding Spontaneous Rule Bootstrapping (Zero External Grammar)</text>')

    s0 = exp6["series"][0]["points"]  # Promoter '11', l=2 (L=8)
    s1 = exp6["series"][1]["points"]  # Promoter '110', l=3 (L=10)
    max_x = 14.0

    for yv in [0.0, 0.25, 0.5, 0.75, 1.0]:
        yy = py0 + ph - yv * ph
        lines.append(f'<line x1="{px0}" y1="{yy:.1f}" x2="{px0 + pw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{px0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.2f}</text>')
    for xv in [0, 2, 4, 6, 8, 10, 12, 14]:
        xx = px0 + (xv / max_x) * pw
        lines.append(f'<line x1="{xx:.1f}" y1="{py0}" x2="{xx:.1f}" y2="{py0 + ph}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{py0 + ph + 15}" text-anchor="middle" class="tick">{xv}</text>')

    for pts_s, col_inv, col_q, dash in [
        (s0, "#34d399", "#38bdf8", ""),
        (s1, "#f59e0b", "#c084fc", "5,4"),
    ]:
        p_inv = " ".join(
            f"{px0 + (p['seed_size'] / max_x) * pw:.1f},{py0 + ph - p['p_spontaneous_invention'] * ph:.1f}"
            for p in pts_s
        )
        p_q = " ".join(
            f"{px0 + (p['seed_size'] / max_x) * pw:.1f},{py0 + ph - p['p_quine_core'] * ph:.1f}"
            for p in pts_s
        )
        da = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<polyline fill="none" stroke="{col_inv}" stroke-width="2.5"{da} points="{p_inv}"/>')
        lines.append(f'<polyline fill="none" stroke="{col_q}" stroke-width="2.2"{da} points="{p_q}"/>')
        for p in pts_s:
            xx = px0 + (p["seed_size"] / max_x) * pw
            lines.append(f'<circle cx="{xx:.1f}" cy="{py0 + ph - p["p_spontaneous_invention"] * ph:.1f}" r="3.0" fill="{col_inv}"/>')
            lines.append(f'<circle cx="{xx:.1f}" cy="{py0 + ph - p["p_quine_core"] * ph:.1f}" r="2.8" fill="{col_q}"/>')

    for idx, (col, label, dash) in enumerate([
        ("#34d399", "P(Invent New Rules) [l=2, L=8]", ""),
        ("#38bdf8", "P(Quine SCC Core) [l=2, L=8]", ""),
        ("#f59e0b", "P(Invent New Rules) [l=3, L=10]", "5,4"),
        ("#c084fc", "P(Quine SCC Core) [l=3, L=10]", "5,4"),
    ]):
        ly = py0 + ph - 68 + idx * 16
        da = f' stroke-dasharray="{dash}"' if dash else ""
        lines.append(f'<line x1="{px0 + 185}" y1="{ly - 3}" x2="{px0 + 205}" y2="{ly - 3}" stroke="{col}" stroke-width="2.4"{da}/>')
        lines.append(f'<text x="{px0 + 211}" y="{ly}" class="tick">{label}</text>')

    lines.append(f'<text x="{px0 + pw / 2:.1f}" y="{py0 + ph + 38}" text-anchor="middle" class="axis">Initial Random Seed Size |F|</text>')
    lines.append(f'<text x="20" y="{py0 + ph / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 20 {py0 + ph / 2:.1f})">Probability</text>')

    # --- Panel B: Assembly Depth vs Pathway Redundancy Scatter + Centroids ---
    qx0, qy0, qw, qh = 565, 86, 440, 290
    lines.append(f'<rect x="{qx0}" y="{qy0}" width="{qw}" height="{qh}" fill="#1e293b" rx="6"/>')
    lines.append(f'<text x="{qx0}" y="{qy0 - 12}" class="axis" font-weight="700">(B) Assembly-Theory Phase Plane: Max Depth vs. log₂(DAG Paths)</text>')

    sample = exp7["plot_sample"]
    max_d_x = max(8.0, max((p["max_depth"] for p in sample), default=10.0) * 1.05)
    max_p_y = max(4.0, max((p["mean_log2_paths"] for p in sample), default=6.0) * 1.08)

    for i in range(5):
        yv = (max_p_y / 4.0) * i
        yy = qy0 + qh - (yv / max_p_y) * qh
        lines.append(f'<line x1="{qx0}" y1="{yy:.1f}" x2="{qx0 + qw}" y2="{yy:.1f}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{qx0 - 8}" y="{yy + 3:.1f}" text-anchor="end" class="tick">{yv:.1f}</text>')
    for i in range(5):
        xv = (max_d_x / 4.0) * i
        xx = qx0 + (xv / max_d_x) * qw
        lines.append(f'<line x1="{xx:.1f}" y1="{qy0}" x2="{xx:.1f}" y2="{qy0 + qh}" stroke="#334155" stroke-width="1"/>')
        lines.append(f'<text x="{xx:.1f}" y="{qy0 + qh + 15}" text-anchor="middle" class="tick">{xv:.0f}</text>')

    p_cols = {
        "DEAD_EGG": "#94a3b8",
        "FINITE_MUSHROOM": "#10b981",
        "PURE_JET": "#f59e0b",
        "INFINITE_MUSHROOM": "#a855f7",
    }
    for pt in sample:
        xx = qx0 + (pt["max_depth"] / max_d_x) * qw
        yy = qy0 + qh - (pt["mean_log2_paths"] / max_p_y) * qh
        lines.append(f'<circle cx="{xx:.1f}" cy="{yy:.1f}" r="3.0" fill="{p_cols[pt["phase"]]}" fill-opacity="0.55"/>')

    # Draw bold phase centroids with white borders
    for phase, stats in exp7["summary_by_phase"].items():
        if stats.get("count", 0) == 0:
            continue
        cx = qx0 + (stats["mean_max_depth"] / max_d_x) * qw
        cy = qy0 + qh - (stats["mean_log2_dag_paths"] / max_p_y) * qh
        lines.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="7.5" fill="{p_cols[phase]}" stroke="#ffffff" stroke-width="2"/>')

    for idx, (phase, label) in enumerate([
        ("DEAD_EGG", "Dead Egg (low depth, low paths)"),
        ("PURE_JET", "Pure Jet (mid depth, tree-like)"),
        ("FINITE_MUSHROOM", "Finite Mushroom (high loops)"),
        ("INFINITE_MUSHROOM", "Infinite Mushroom (max complexity)"),
    ]):
        ly = qy0 + 20 + idx * 16
        lines.append(f'<circle cx="{qx0 + 18}" cy="{ly - 3}" r="4.5" fill="{p_cols[phase]}" stroke="#ffffff" stroke-width="1"/>')
        lines.append(f'<text x="{qx0 + 28}" y="{ly}" class="tick">{label}</text>')

    lines.append(f'<text x="{qx0 + qw / 2:.1f}" y="{qy0 + qh + 38}" text-anchor="middle" class="axis">Max Minimal Assembly Depth max a_G(w)</text>')
    lines.append(f'<text x="520" y="{qy0 + qh / 2:.1f}" text-anchor="middle" class="axis" transform="rotate(-90 520 {qy0 + qh / 2:.1f})">Mean log₂(DAG Synthesis Paths)</text>')

    lines.append("</svg>")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines))


def main() -> None:
    t0 = time.perf_counter()
    print("Running Exp 5: Inhibitory Self-Braking Jets & Bistable Symbolic Cell Types...")
    exp5 = run_exp5_inhibitory_dynamics()
    print("Running Exp 6: Higher-Order Self-Encoding Grammars (Zero External Rules)...")
    exp6 = run_exp6_self_encoding_bootstrapping()
    print("Running Exp 7: Symbolic Assembly Depth x Pathway Redundancy Signature...")
    exp7 = run_exp7_assembly_signature()
    dt = round(time.perf_counter() - t0, 3)

    results = {
        "runtime_sec": dt,
        "exp5_inhibitory_dynamics": exp5,
        "exp6_self_encoding_bootstrapping": exp6,
        "exp7_assembly_signature": exp7,
    }

    res_dir = os.path.join(ROOT, "results")
    fig_dir = os.path.join(res_dir, "figures")
    os.makedirs(fig_dir, exist_ok=True)

    with open(os.path.join(res_dir, "deep_experiment_results.json"), "w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2)

    write_svg_inhibitory(exp5, os.path.join(fig_dir, "inhibitory_self_braking_and_bistability.svg"))
    write_svg_self_encoding_and_assembly(
        exp6, exp7, os.path.join(fig_dir, "self_encoding_and_assembly_signature.svg")
    )

    print(f"\nCompleted Exp 5–7 in {dt:.3f}s.")
    print("Exp 5A Peak Finite Mushroom:", exp5["exp5a_self_braking_sweep"]["peak_finite_mushroom"])
    print("Exp 5A Peak Self-Braked:", exp5["exp5a_self_braking_sweep"]["peak_self_braked"])
    print("Exp 5B Bistability Sweep:", exp5["exp5b_bistability_sweep"]["points"])
    print("Exp 7 Summary by Phase:")
    for ph, st in exp7["summary_by_phase"].items():
        print(f"  {ph:18s}: {st}")


if __name__ == "__main__":
    main()
