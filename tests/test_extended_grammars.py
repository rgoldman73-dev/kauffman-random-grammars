"""Unit tests for deep extensions of Kauffman Random Grammars:
  1. Inhibitory Self-Braking Jets & Bistable Symbolic Cell Types
  2. Higher-Order Self-Encoding Grammars (Quine Core & Spontaneous Rule Invention)
  3. Symbolic Assembly Depth & Pathway Redundancy Signature
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))

from extended_grammars import (
    InhibitoryGrammar,
    InhibitoryRule,
    SelfEncodingCodec,
    compute_assembly_signature,
    compute_inhibitory_closure,
    compute_self_encoding_closure,
)
from random_grammars import Grammar, Rule, compute_closure


def test_self_braking_jet() -> None:
    """An expanding rule 01 -> 0011 that explodes to infinity WITHOUT inhibition
    autonomously arrests itself into a finite Egg WITH inhibitor motif '0011'!
    """
    g_inh = InhibitoryGrammar((InhibitoryRule("01", "0011", inhibitor="0011"),))
    g_free = g_inh.to_uninhibited()

    # Uninhibited: infinite Pure Jet!
    res_free = compute_closure(g_free, ["01"], max_strings=30, max_len=20, max_steps=15)
    assert res_free.truncated and res_free.phase == "PURE_JET"

    # Inhibited: fires once to create '0011', which immediately silences the rule!
    res_inh = compute_inhibitory_closure(g_inh, ["01"], max_strings=30, max_len=20, max_steps=15)
    assert not res_inh.truncated
    assert res_inh.nodes == {"01", "0011"}
    assert res_inh.self_braked
    assert res_inh.rules_inhibited_during_run == 1
    assert res_inh.phase == "DEAD_EGG"
    print("[PASS] test_self_braking_jet")


def test_inhibitory_bistable_cell_types() -> None:
    """Mutually-repressing rules create TWO incompatible Symbolic Cell Types from the same food!"""
    # Food = {"0000"}
    # Pathway A (activated by "101", repressed by "111"): "0000" -> "1010" (contains "101")
    # Pathway B (activated by "111", repressed by "101"): "0000" -> "1110" (contains "111")
    g = InhibitoryGrammar((
        InhibitoryRule("0000", "1010", enzyme="101", inhibitor="111"),
        InhibitoryRule("0000", "1110", enzyme="111", inhibitor="101"),
    ))
    # Without triggers: dormant Egg
    base = compute_inhibitory_closure(g, ["0000"])
    assert base.nodes == {"0000"}

    # Trigger A ("101") locks into Cell Type A ("1010"), blocking Pathway B
    cell_a = compute_inhibitory_closure(g, ["0000", "101"])
    assert "1010" in cell_a.nodes and "1110" not in cell_a.nodes

    # Trigger B ("111") locks into Cell Type B ("1110"), blocking Pathway A
    cell_b = compute_inhibitory_closure(g, ["0000", "111"])
    assert "1110" in cell_b.nodes and "1010" not in cell_b.nodes

    # Both triggers simultaneously: mutual repression! Neither fires!
    blocked = compute_inhibitory_closure(g, ["0000", "101", "111"])
    assert "1010" not in blocked.nodes and "1110" not in blocked.nodes
    print("[PASS] test_inhibitory_bistable_cell_types")


def test_self_encoding_quine_core() -> None:
    """Zero external grammar: two strings decode into rules that mutually synthesize each other!"""
    codec = SelfEncodingCodec(promoter="11", lhs_len=2, allow_length_change=False)
    # q1 = "110010" -> promoter "11", lhs="00", rhs="10" (rewrites "00" -> "10")
    # q2 = "111000" -> promoter "11", lhs="10", rhs="00" (rewrites "10" -> "00")
    # Applying q1's rule (00->10) to q2="111000" yields "111010";
    # Even cleaner: q1 = "110100" (01 -> 00) and q2 = "110001" (00 -> 01):
    # Wait: q1 = "110100" -> rule (01 -> 00) applied to q2 = "110001" gives "110000",
    # Let's make an EXACT 2-string cycle!
    # String A = "110001" (encodes 00 -> 01); String B = "110100" (encodes 01 -> 00).
    # Wait: applying (00 -> 01) to "110001" replaces "00" -> "01" yielding "110101"!
    # Better: use 1-bit suffix payload!
    # A = "1100010" has "11" + "00" + "01" + "0", let's check decoded rules:
    # A = "110110" -> rule (01 -> 10); B = "111001" -> rule (10 -> 01).
    # Look at A = "1101" (wait need len 6):
    # With lhs_len=2, promoter="11":
    #   q1 = "110010" (encodes 00 -> 10)
    #   q2 = "111000" (encodes 10 -> 00)
    # Start from seed = ["110010", "111000"]:
    #   rule(00->10) on q1="110010" gives "111010"
    #   rule(10->00) on "111010" gives "110010" (= q1!) and "111000" (= q2!)
    # So q1, q2, "111010" form a SELF-ENCODING QUINE SCC with ZERO external grammar!
    res = compute_self_encoding_closure(codec, ["110010", "111000"])
    assert not res.truncated
    assert "110010" in res.quine_core and "111000" in res.quine_core
    assert len(res.nontrivial_sccs) >= 1
    print("[PASS] test_self_encoding_quine_core: core =", sorted(res.quine_core))


def test_self_encoding_spontaneous_rule_invention() -> None:
    """Seed encodes 1 initial rule whose rewrite synthesizes a NEW string encoding a NEW rule!"""
    codec = SelfEncodingCodec(promoter="11", lhs_len=2, allow_length_change=False)
    # Seed 1: "110001" encodes rule (00 -> 01).
    # Seed 2: "1100100" -> Wait: "100110010" has "00" before "11"? No:
    # Seed 1: "110001" (rule: 00 -> 01)
    # Seed 2: "1000010" -> has NO "11"! Replacing "00" at index 1 gives "1010010",
    # Replacing "00" in "100010" -> Wait: if Seed 2 = "10010100" and rule (00 -> 11) fires:
    # Seed 1 = "110011" -> encodes (00 -> 11)!
    # Seed 2 = "000110" -> NO "11" initially (actually has "11" at pos 3).
    # Better: Seed 1 = "110010" (encodes 00 -> 10), Seed 2 = "1000101" (no "11" -> 0 rules!).
    # Wait: how to create "11" from "00 -> 10" on "1000101"?
    # Look: "1" + "00" -> "1" + "10" = "110"!
    # If Seed 2 = "1000110" -> wait "0110" already has "11".
    # Take Seed 2 = "10001010" (NO "11" anywhere!).
    # Apply (00 -> 10) at index 1: "1" + "10" + "01010" = "11001010" -> NOW has promoter "11" + "00" + "10"!
    # Better, make it invent a DIFFERENT rule (01 -> 10)!
    # Seed 2 = "1000100" -> no "11"! Wait: index 1 is "00", after -> "1100100" (00->10 again).
    # Take Seed 2 = "1001010" (no "11"): apply (00->10) at index 1 -> "1" + "10" + "1010" = "1101010" ->
    # promoter "11" followed by lhs="01", rhs="01" (identity).
    # Take Seed 2 = "1001000" (no "11"): index 1 "00" -> "10" yields "1101000" ->
    # promoter "11" followed by lhs="01", rhs="00" (BRAND NEW RULE 01 -> 00!!).
    res = compute_self_encoding_closure(codec, ["110010", "1001000"])
    assert Rule("00", "10") in res.initial_rules
    assert Rule("01", "00") in res.invented_rules
    assert len(res.invented_rules) >= 1
    print("[PASS] test_self_encoding_spontaneous_rule_invention: invented =", res.invented_rules)


def test_assembly_signature_separation() -> None:
    """Verify exact Assembly Depth & Pathway Redundancy calculations on Egg vs Mushroom."""
    # Acyclic Egg: 111 -> 11 -> 1 -> 0
    g_egg = Grammar((Rule("11", "1"), Rule("1", "0")))
    egg = compute_closure(g_egg, ["111"])
    sig_egg = compute_assembly_signature(egg)
    assert sig_egg.phase == "DEAD_EGG"
    assert sig_egg.feedback_fraction == 0.0
    assert sig_egg.max_assembly_depth >= 2

    # Mushroom with convergent pathways
    g_mush = Grammar((Rule("01", "10"), Rule("10", "01"), Rule("00", "11"), Rule("11", "00")))
    mush = compute_closure(g_mush, ["0100"])
    sig_mush = compute_assembly_signature(mush)
    assert sig_mush.phase == "FINITE_MUSHROOM"
    assert sig_mush.feedback_fraction == 1.0
    assert sig_mush.mean_in_degree >= 2.0
    assert sig_mush.mean_log2_dag_paths > 0.0
    print("[PASS] test_assembly_signature_separation:", sig_egg, sig_mush)


if __name__ == "__main__":
    test_self_braking_jet()
    test_inhibitory_bistable_cell_types()
    test_self_encoding_quine_core()
    test_self_encoding_spontaneous_rule_invention()
    test_assembly_signature_separation()
    print("ALL 5 EXTENDED RANDOM GRAMMAR UNIT TESTS PASSED.")
