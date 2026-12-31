"""Unit tests for Kauffman Random Grammars (Eggs, Jets, Mushrooms & Symbolic RAFs)."""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))

from random_grammars import (
    Grammar,
    Rule,
    analytical_balanced_mushroom_threshold,
    compute_closure,
    find_self_embedding_witness,
    max_symbolic_caf,
    max_symbolic_raf,
    probe_leaky_egg_invasion,
)


def test_dead_egg_weight_decreasing() -> None:
    """Strictly length-decreasing grammar produces an acyclic finite DEAD_EGG."""
    g = Grammar((Rule("11", "0"), Rule("10", "0"), Rule("01", "0")))
    res = compute_closure(g, ["1101"])
    assert not res.truncated
    assert res.phase == "DEAD_EGG"
    assert len(res.nontrivial_sccs) == 0
    assert res.self_embedding_witness is None
    assert "0" in res.nodes
    print("[PASS] test_dead_egg_weight_decreasing")


def test_finite_mushroom_balanced_cycle() -> None:
    """Length-preserving cycle produces a FINITE_MUSHROOM with regenerated founder."""
    g = Grammar((Rule("01", "10"), Rule("10", "01")))
    res = compute_closure(g, ["010"])
    assert not res.truncated
    assert res.phase == "FINITE_MUSHROOM"
    assert res.nodes == {"010", "100", "001"}
    assert "010" in res.founder_regenerated
    assert len(res.nontrivial_sccs) == 1
    assert res.nontrivial_sccs[0] == {"010", "100", "001"}
    print("[PASS] test_finite_mushroom_balanced_cycle")


def test_pure_jet_self_embedding() -> None:
    """Self-embedding expansion 01 -> 0011 with no reverse rule yields PURE_JET."""
    g = Grammar((Rule("01", "0011"),))
    res = compute_closure(g, ["01"], max_strings=20, max_len=20, max_steps=15)
    assert res.truncated
    assert res.phase == "PURE_JET"
    assert len(res.nontrivial_sccs) == 0
    assert res.self_embedding_witness == ("01->0011",)
    print("[PASS] test_pure_jet_self_embedding")


def test_infinite_mushroom_feedback_plus_jet() -> None:
    """Feedback cycle PLUS expanding branch yields an INFINITE_MUSHROOM."""
    g = Grammar((Rule("01", "10"), Rule("10", "01"), Rule("10", "100")))
    res = compute_closure(g, ["01"], max_strings=40, max_len=14, max_steps=20)
    assert res.truncated
    assert res.phase == "INFINITE_MUSHROOM"
    assert "01" in res.autonomous_core and "10" in res.autonomous_core
    assert res.self_embedding_witness is not None
    print("[PASS] test_infinite_mushroom_feedback_plus_jet")


def test_two_step_motif_witness() -> None:
    """Detect a 2-step self-embedding motif cycle: 01 -> 110 -> 1010."""
    g = Grammar((Rule("01", "110"), Rule("110", "1010")))
    w = find_self_embedding_witness(g)
    assert w is not None and len(w) == 2
    print("[PASS] test_two_step_motif_witness:", w)


def test_catalytic_leaky_egg_ignition() -> None:
    """Dormant closed Egg explodes into infinite Jet on single-string enzyme invasion!"""
    # Rule 1 (enzyme '111'): 01 -> 0011 (self-embedding Jet!)
    # Rule 2 (enzyme '000'): 01 -> 10 (harmless swap)
    g = Grammar((Rule("01", "0011", enzyme="111"), Rule("01", "10", enzyme="000")))
    egg = compute_closure(g, ["01"])
    # Neither '111' nor '000' is present in {'01'} => completely dormant closed Egg!
    assert not egg.truncated
    assert egg.nodes == {"01"}
    assert egg.phase == "DEAD_EGG"

    # Invader '00' matches neither enzyme -> IMMUNE
    outcome_imm, _ = probe_leaky_egg_invasion(g, egg.nodes, "00")
    assert outcome_imm == "IMMUNE"

    # Invader '000' unlocks only 01 -> 10 -> SWITCHING (finite assimilation)
    outcome_sw, res_sw = probe_leaky_egg_invasion(g, egg.nodes, "000")
    assert outcome_sw == "SWITCHING"
    assert res_sw.nodes == {"01", "000", "10"}

    # Invader '111' unlocks self-embedding Jet 01 -> 0011 -> LEAKY_IGNITION!
    outcome_lk, res_lk = probe_leaky_egg_invasion(g, egg.nodes, "111", max_len=18)
    assert outcome_lk == "LEAKY_IGNITION"
    assert res_lk.truncated
    print("[PASS] test_catalytic_leaky_egg_ignition")


def test_max_symbolic_raf_vs_caf_dormant_ignition() -> None:
    """Verify exact Symbolic RAF vs Symbolic CAF separation (Dormant Mushroom -> Ignition)."""
    # Food = {"000", "111"}
    # Rule A (enzyme "10"): "000" -> "010"  (produces "010" containing "01"!)
    # Rule B (enzyme "01"): "111" -> "101"  (produces "101" containing "10"!)
    # Rule C (enzyme "1111"): "010" -> "001" (dead branch)
    g = Grammar((
        Rule("000", "010", enzyme="10"),
        Rule("111", "101", enzyme="01"),
        Rule("010", "001", enzyme="1111"),
    ))
    food = ["000", "111"]
    universe = {"000", "111", "010", "101", "001"}

    # Sequentially (CAF), NEITHER enzyme ("10" or "01") is in food => CAF is EMPTY!
    caf_mols, caf_rxns = max_symbolic_caf(g, food, universe)
    assert len(caf_rxns) == 0 and len(caf_mols) == 0

    # Reflexively (RAF), {"000"->"010", "111"->"101"} mutually catalyze each other => RAF is NON-EMPTY!
    raf_mols, raf_rxns = max_symbolic_raf(g, food, universe)
    assert len(raf_rxns) == 2
    assert raf_mols == {"000", "111", "010", "101"}

    # Injecting a SINGLE transient seed containing "01" ignites the dormant RAF into a live CAF!
    ignited = compute_closure(g, ["000", "111", "01"])
    assert "101" in ignited.nodes and "010" in ignited.nodes

    # Check analytical balanced threshold helper
    mc = analytical_balanced_mushroom_threshold(str_len=8, rule_len=4, alphabet_size=2)
    assert abs(mc - 16.0 / 5.0) < 1e-12
    print("[PASS] test_max_symbolic_raf_vs_caf_dormant_ignition")


if __name__ == "__main__":
    test_dead_egg_weight_decreasing()
    test_finite_mushroom_balanced_cycle()
    test_pure_jet_self_embedding()
    test_infinite_mushroom_feedback_plus_jet()
    test_two_step_motif_witness()
    test_catalytic_leaky_egg_ignition()
    test_max_symbolic_raf_vs_caf_dormant_ignition()
    print("ALL 7 RANDOM GRAMMAR UNIT TESTS PASSED.")
