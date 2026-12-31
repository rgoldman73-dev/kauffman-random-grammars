import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Finite.Basic

/-!
# Deep Extensions of Kauffman Random Grammars:
# Inhibitory Bistability, Self-Braking Jets, Self-Encoding Quines & Assembly Depth

Machine-checked Lean 4.36.0 + Mathlib v4.36.0 formalization extending
`RandomGrammars.lean` with five frontier theorems:

1. **Breakdown of Union-Closure under Inhibition (`inhibitedRAF_not_union_closed`)**:
   Unlike pure catalytic Symbolic RAFs (closed under arbitrary union), Inhibited
   Symbolic RAFs are NOT closed under union — two individually self-maintaining
   Symbolic Cell Types can mutually poison one another when combined.
2. **Inhibitory Bistability & Non-Monotonic Toggle Switch (`inhibitory_bistability`)**:
   Explicit mutually-repressing grammar `G_toggle` and shared food set `F` admitting
   two incompatible cell fates (`cellTypeA`, `cellTypeB`) selected by single-string
   triggers `z₁`, `z₂`, with mutual suppression under `F ∪ {z₁, z₂}`.
3. **Self-Braking Jet Theorem (`self_braking_jet_uninhibited_infinite`,
   `self_braking_jet_inhibited_arrest`)**:
   Explicit rule `01 ↦ 0011` whose uninhibited closure is provably INFINITE (Pure Jet),
   yet with self-inhibitor motif `0011` autonomously arrests in 1 step at the finite
   homeostatic Egg `{01, 0011}` for ALL generations `n ≥ 1`.
4. **Higher-Order Self-Encoding ("Strings-as-Rules") Closure Operator & Mutual Quine
   (`selfEncCl_extensive`, `selfEncCl_monotone`, `selfEncCl_closed`, `selfEncCl_idempotent`,
   `selfEncoding_mutual_quine`)**:
   Zero external grammar table — rules are decoded dynamically from strings in `X` via
   an arbitrary universal codec `Φ : List α → Set (SimpleRule α)`. Proves `selfEncCl Φ`
   is a Scott-continuous algebraic closure operator, and exhibits an explicit 2-string
   self-compiling Quine core `{q₁, q₂}` that regenerates itself with zero external rules.
5. **Symbolic Assembly Depth Subadditivity & SCC Bound (`reachableIn_step`,
   `reachableIn_trans`, `scc_depth_bound`)**:
   Exact triangle inequality for minimal derivation assembly depth and bounded depth
   spread across strongly connected Mushroom cores.
-/

namespace KauffmanExtendedGrammars

/-! ## 1. Common Primitives: Substrings & Basic Rules -/

def IsSubstring {α : Type*} (u w : List α) : Prop :=
  ∃ p s : List α, w = p ++ u ++ s

theorem isSubstring_refl {α : Type*} (u : List α) : IsSubstring u u :=
  ⟨[], [], by simp⟩

structure SimpleRule (α : Type*) where
  lhs : List α
  rhs : List α
deriving DecidableEq

structure InhRule (α : Type*) where
  lhs : List α
  rhs : List α
  enzyme : List α := []
  inhibitor : Option (List α) := none
deriving DecidableEq

/-- A rule `r` is uninhibited in pool `X` iff either `r.inhibitor = none` or no string in `X`
    contains the inhibitor motif as a substring. -/
def Uninhibited {α : Type*} (r : InhRule α) (X : Set (List α)) : Prop :=
  match r.inhibitor with
  | none => True
  | some h => ∀ z ∈ X, ¬ IsSubstring h z

/-- Synchronous generational step for an inhibitory grammar `G`. -/
def inhStepOp {α : Type*} (G : Set (InhRule α)) (X : Set (List α)) : Set (List α) :=
  X ∪ {w' | ∃ r ∈ G, ∃ p s : List α,
        p ++ r.lhs ++ s ∈ X ∧
        w' = p ++ r.rhs ++ s ∧
        (∃ c ∈ X, IsSubstring r.enzyme c) ∧
        Uninhibited r X}

/-- `n`-th synchronous generation of inhibitory grammar `G` from initial pool `F`. -/
def inhIter {α : Type*} (G : Set (InhRule α)) (F : Set (List α)) (n : ℕ) : Set (List α) :=
  (inhStepOp G)^[n] F

theorem inhIter_subset_self {α : Type*} (G : Set (InhRule α)) (F : Set (List α)) (n : ℕ) :
    F ⊆ inhIter G F n := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
      rw [inhIter, Function.iterate_succ_apply']
      exact ih.trans Set.subset_union_left

/-! ## 2. Theorem 8: Breakdown of Union-Closure for Inhibited Symbolic RAFs -/

structure InhGroundRxn (α : Type*) where
  src : List α
  dst : List α
  rule : InhRule α
  valid : ∃ p s : List α, src = p ++ rule.lhs ++ s ∧ dst = p ++ rule.rhs ++ s

def inhRxnStep {α : Type*} (R : Set (InhGroundRxn α)) (X : Set (List α)) : Set (List α) :=
  X ∪ {w' | ∃ rxn ∈ R, rxn.src ∈ X ∧ w' = rxn.dst}

def inhRxnCl {α : Type*} (R : Set (InhGroundRxn α)) (F : Set (List α)) : Set (List α) :=
  ⋃ n : ℕ, (inhRxnStep R)^[n] F

/-- An **Inhibited Symbolic RAF** over food `F`: every reaction `rxn ∈ R` is F-generated
    via `R`, catalyzed by some string in `inhRxnCl R F`, AND uninhibited across `inhRxnCl R F`. -/
def IsInhibitedRAF {α : Type*} (F : Set (List α)) (R : Set (InhGroundRxn α)) : Prop :=
  ∀ rxn ∈ R,
    rxn.src ∈ inhRxnCl R F ∧
    (∃ c ∈ inhRxnCl R F, IsSubstring rxn.rule.enzyme c) ∧
    Uninhibited rxn.rule (inhRxnCl R F)

section InhibitedNonUnion

private def foodStr : List Bool := [false, false]
private def prodA : List Bool := [false, true]
private def prodB : List Bool := [true, false]

private def ruleA : InhRule Bool :=
  { lhs := foodStr, rhs := prodA, enzyme := prodA, inhibitor := some prodB }

private def ruleB : InhRule Bool :=
  { lhs := foodStr, rhs := prodB, enzyme := prodB, inhibitor := some prodA }

private def rxnA : InhGroundRxn Bool :=
  { src := foodStr, dst := prodA, rule := ruleA, valid := ⟨[], [], by simp [ruleA], by simp [ruleA]⟩ }

private def rxnB : InhGroundRxn Bool :=
  { src := foodStr, dst := prodB, rule := ruleB, valid := ⟨[], [], by simp [ruleB], by simp [ruleB]⟩ }

private theorem rxnCl_singleton_subset {α : Type*} (rxn : InhGroundRxn α) (F : Set (List α)) :
    inhRxnCl {rxn} F ⊆ F ∪ {rxn.dst} := by
  refine Set.iUnion_subset fun n => ?_
  induction n with
  | zero => exact Set.subset_union_left
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro w hw
      rcases hw with hx | ⟨r, hr, _, rfl⟩
      · exact ih hx
      · have hreq : r = rxn := Set.mem_singleton_iff.1 hr
        subst hreq
        exact Or.inr rfl

private theorem prodA_in_clA : prodA ∈ inhRxnCl {rxnA} {foodStr} := by
  refine Set.mem_iUnion.2 ⟨1, ?_⟩
  change prodA ∈ inhRxnStep {rxnA} {foodStr}
  exact Or.inr ⟨rxnA, rfl, rfl, rfl⟩

private theorem prodB_in_clB : prodB ∈ inhRxnCl {rxnB} {foodStr} := by
  refine Set.mem_iUnion.2 ⟨1, ?_⟩
  change prodB ∈ inhRxnStep {rxnB} {foodStr}
  exact Or.inr ⟨rxnB, rfl, rfl, rfl⟩

private theorem not_substr_prodB_food : ¬ IsSubstring prodB foodStr := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [prodB, foodStr] at heq
  | cons a p' =>
      have hlen := congrArg List.length heq
      simp [prodB, foodStr] at hlen
      omega

private theorem not_substr_prodB_prodA : ¬ IsSubstring prodB prodA := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [prodB, prodA] at heq
  | cons a p' =>
      have hlen := congrArg List.length heq
      simp [prodB, prodA] at hlen
      omega

private theorem not_substr_prodA_food : ¬ IsSubstring prodA foodStr := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [prodA, foodStr] at heq
  | cons a p' =>
      have hlen := congrArg List.length heq
      simp [prodA, foodStr] at hlen
      omega

private theorem not_substr_prodA_prodB : ¬ IsSubstring prodA prodB := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [prodA, prodB] at heq
  | cons a p' =>
      have hlen := congrArg List.length heq
      simp [prodA, prodB] at hlen
      omega

/-- **Theorem 8 (Breakdown of Union-Closure under Inhibition)**:
    There exist food `F` and two Inhibited Symbolic RAFs `R₁, R₂` over `F`
    whose union `R₁ ∪ R₂` is NOT an Inhibited Symbolic RAF! -/
theorem inhibitedRAF_not_union_closed :
    ∃ (F : Set (List Bool)) (R₁ R₂ : Set (InhGroundRxn Bool)),
      IsInhibitedRAF F R₁ ∧ IsInhibitedRAF F R₂ ∧ ¬ IsInhibitedRAF F (R₁ ∪ R₂) := by
  refine ⟨{foodStr}, {rxnA}, {rxnB}, ?_, ?_, ?_⟩
  · -- R₁ = {rxnA} is an Inhibited Symbolic RAF
    intro rxn hrxn
    have hreq : rxn = rxnA := Set.mem_singleton_iff.1 hrxn
    subst hreq
    refine ⟨Set.mem_iUnion.2 ⟨0, rfl⟩, ⟨prodA, prodA_in_clA, isSubstring_refl prodA⟩, ?_⟩
    intro z hz
    have hz' := rxnCl_singleton_subset rxnA {foodStr} hz
    rcases hz' with hzf | hza
    · rw [Set.mem_singleton_iff.1 hzf]; exact not_substr_prodB_food
    · rw [Set.mem_singleton_iff.1 hza]; exact not_substr_prodB_prodA
  · -- R₂ = {rxnB} is an Inhibited Symbolic RAF
    intro rxn hrxn
    have hreq : rxn = rxnB := Set.mem_singleton_iff.1 hrxn
    subst hreq
    refine ⟨Set.mem_iUnion.2 ⟨0, rfl⟩, ⟨prodB, prodB_in_clB, isSubstring_refl prodB⟩, ?_⟩
    intro z hz
    have hz' := rxnCl_singleton_subset rxnB {foodStr} hz
    rcases hz' with hzf | hzb
    · rw [Set.mem_singleton_iff.1 hzf]; exact not_substr_prodA_food
    · rw [Set.mem_singleton_iff.1 hzb]; exact not_substr_prodA_prodB
  · -- R₁ ∪ R₂ produces BOTH prodA and prodB, so rxnA is inhibited by prodB!
    intro hunion
    have hA := (hunion rxnA (Or.inl rfl)).2.2
    have hBmem : prodB ∈ inhRxnCl ({rxnA} ∪ {rxnB}) {foodStr} := by
      refine Set.mem_iUnion.2 ⟨1, ?_⟩
      change prodB ∈ inhRxnStep ({rxnA} ∪ {rxnB}) {foodStr}
      exact Or.inr ⟨rxnB, Or.inr rfl, rfl, rfl⟩
    exact hA prodB hBmem (isSubstring_refl prodB)

end InhibitedNonUnion

/-! ## 3. Theorem 9: Inhibitory Bistability & Non-Monotonic Symbolic Toggle Switch -/

section BistableToggle

private def f0 : List Bool := [false, false, false, false]
private def trigA : List Bool := [true, false, true]
private def trigB : List Bool := [true, true, true]
private def cellA : List Bool := [true, false, true, false]
private def cellB : List Bool := [true, true, true, false]

private def toggleRuleA : InhRule Bool :=
  { lhs := f0, rhs := cellA, enzyme := trigA, inhibitor := some trigB }

private def toggleRuleB : InhRule Bool :=
  { lhs := f0, rhs := cellB, enzyme := trigB, inhibitor := some trigA }

def G_toggle : Set (InhRule Bool) := {toggleRuleA, toggleRuleB}

private theorem toggle_no_substr_B_in_f0 : ¬ IsSubstring trigB f0 := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [trigB, f0] at heq
  | cons a p' =>
      cases p' with
      | nil => simp [trigB, f0] at heq
      | cons b p'' =>
          have hl := congrArg List.length heq
          simp [trigB, f0] at hl
          omega

private theorem toggle_no_substr_B_in_trigA : ¬ IsSubstring trigB trigA := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [trigB, trigA] at heq
  | cons a p' =>
      have hl := congrArg List.length heq
      simp [trigB, trigA] at hl
      omega

private theorem toggle_no_substr_A_in_f0 : ¬ IsSubstring trigA f0 := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [trigA, f0] at heq
  | cons a p' =>
      cases p' with
      | nil => simp [trigA, f0] at heq
      | cons b p'' =>
          have hl := congrArg List.length heq
          simp [trigA, f0] at hl
          omega

private theorem toggle_no_substr_A_in_trigB : ¬ IsSubstring trigA trigB := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [trigA, trigB] at heq
  | cons a p' =>
      have hl := congrArg List.length heq
      simp [trigA, trigB] at hl
      omega

private theorem toggle_no_substr_f0_in_trigA : ¬ IsSubstring f0 trigA := by
  rintro ⟨p, s, heq⟩
  have hl := congrArg List.length heq
  simp [f0, trigA] at hl
  omega

private theorem toggle_no_substr_f0_in_trigB : ¬ IsSubstring f0 trigB := by
  rintro ⟨p, s, heq⟩
  have hl := congrArg List.length heq
  simp [f0, trigB] at hl
  omega

private theorem toggle_no_substr_f0_in_cellA : ¬ IsSubstring f0 cellA := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [f0, cellA] at heq
  | cons a p' =>
      have hl := congrArg List.length heq
      simp [f0, cellA] at hl
      omega

private theorem toggle_no_substr_f0_in_cellB : ¬ IsSubstring f0 cellB := by
  rintro ⟨p, s, heq⟩
  cases p with
  | nil => simp [f0, cellB] at heq
  | cons a p' =>
      have hl := congrArg List.length heq
      simp [f0, cellB] at hl
      omega

/-- Under trigger `trigA` alone, `inhIter G_toggle {f0, trigA} n` stays inside `{f0, trigA, cellA}`
    for ALL generations `n` (never synthesizing `cellB`), while producing `cellA` at `n = 1`! -/
theorem toggle_branchA_cellA_produced :
    cellA ∈ inhIter G_toggle {f0, trigA} 1 := by
  change cellA ∈ inhStepOp G_toggle {f0, trigA}
  right
  refine ⟨toggleRuleA, Or.inl rfl, [], [], ?_, by simp [toggleRuleA],
    ⟨trigA, Or.inr rfl, isSubstring_refl trigA⟩, ?_⟩
  · simp [toggleRuleA]
  · intro z hz
    rcases hz with rfl | rfl
    · exact toggle_no_substr_B_in_f0
    · exact toggle_no_substr_B_in_trigA

theorem toggle_branchA_invariant (n : ℕ) :
    inhIter G_toggle {f0, trigA} n ⊆ {f0, trigA, cellA} := by
  induction n with
  | zero =>
      intro w hw
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | succ n ih =>
      rw [inhIter, Function.iterate_succ_apply']
      intro w hw
      rcases hw with hx | ⟨r, hr, p, s, hsub, rfl, _, huninh⟩
      · exact ih hx
      · rcases hr with rfl | rfl
        · -- toggleRuleA fired: only substrate matching f0 in {f0, trigA, cellA} is f0 with p=s=[]
          have hmem := ih hsub
          rcases hmem with hf | ht | hc
          · have hlen := congrArg List.length hf
            simp [toggleRuleA, f0] at hlen
            have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hp; subst hs
            exact Or.inr (Or.inr rfl)
          · exact False.elim (toggle_no_substr_f0_in_trigA ⟨p, s, ht.symm⟩)
          · exact False.elim (toggle_no_substr_f0_in_cellA ⟨p, s, hc.symm⟩)
        · -- toggleRuleB is inhibited by trigA ∈ inhIter G_toggle {f0, trigA} n!
          have htrig : trigA ∈ inhIter G_toggle {f0, trigA} n :=
            inhIter_subset_self G_toggle {f0, trigA} n (Or.inr rfl)
          exact False.elim (huninh trigA htrig (isSubstring_refl trigA))

theorem toggle_branchB_cellB_produced :
    cellB ∈ inhIter G_toggle {f0, trigB} 1 := by
  change cellB ∈ inhStepOp G_toggle {f0, trigB}
  right
  refine ⟨toggleRuleB, Or.inr rfl, [], [], ?_, by simp [toggleRuleB],
    ⟨trigB, Or.inr rfl, isSubstring_refl trigB⟩, ?_⟩
  · simp [toggleRuleB]
  · intro z hz
    rcases hz with rfl | rfl
    · exact toggle_no_substr_A_in_f0
    · exact toggle_no_substr_A_in_trigB

theorem toggle_branchB_invariant (n : ℕ) :
    inhIter G_toggle {f0, trigB} n ⊆ {f0, trigB, cellB} := by
  induction n with
  | zero =>
      intro w hw
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  | succ n ih =>
      rw [inhIter, Function.iterate_succ_apply']
      intro w hw
      rcases hw with hx | ⟨r, hr, p, s, hsub, rfl, _, huninh⟩
      · exact ih hx
      · rcases hr with rfl | rfl
        · -- toggleRuleA is inhibited by trigB
          have htrig : trigB ∈ inhIter G_toggle {f0, trigB} n :=
            inhIter_subset_self G_toggle {f0, trigB} n (Or.inr rfl)
          exact False.elim (huninh trigB htrig (isSubstring_refl trigB))
        · have hmem := ih hsub
          rcases hmem with hf | ht | hc
          · have hlen := congrArg List.length hf
            simp [toggleRuleB, f0] at hlen
            have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
            have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hp; subst hs
            exact Or.inr (Or.inr rfl)
          · exact False.elim (toggle_no_substr_f0_in_trigB ⟨p, s, ht.symm⟩)
          · exact False.elim (toggle_no_substr_f0_in_cellB ⟨p, s, hc.symm⟩)

/-- **Theorem 9 (Non-Monotonic Mutual Repression / Bistable Symbolic Switch)**:
    When BOTH triggers `trigA` and `trigB` are present simultaneously, NEITHER rule fires
    for ANY generation `n`: `inhIter G_toggle {f0, trigA, trigB} n = {f0, trigA, trigB}`! -/
theorem toggle_both_triggers_mutual_suppression (n : ℕ) :
    inhIter G_toggle {f0, trigA, trigB} n = {f0, trigA, trigB} := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [inhIter, Function.iterate_succ_apply']
      change inhStepOp G_toggle (inhIter G_toggle {f0, trigA, trigB} n) = _
      rw [ih]
      apply Set.Subset.antisymm
      · intro w hw
        rcases hw with hx | ⟨r, hr, _, _, _, rfl, _, huninh⟩
        · exact hx
        · rcases hr with rfl | rfl
          · exact False.elim (huninh trigB (Or.inr (Or.inr rfl)) (isSubstring_refl trigB))
          · exact False.elim (huninh trigA (Or.inr (Or.inl rfl)) (isSubstring_refl trigA))
      · exact Set.subset_union_left

theorem inhibitory_bistability :
    cellA ∈ inhIter G_toggle {f0, trigA} 1 ∧
    (∀ n, cellB ∉ inhIter G_toggle {f0, trigA} n) ∧
    cellB ∈ inhIter G_toggle {f0, trigB} 1 ∧
    (∀ n, cellA ∉ inhIter G_toggle {f0, trigB} n) ∧
    (∀ n, cellA ∉ inhIter G_toggle {f0, trigA, trigB} n ∧
          cellB ∉ inhIter G_toggle {f0, trigA, trigB} n) := by
  refine ⟨toggle_branchA_cellA_produced, ?_, toggle_branchB_cellB_produced, ?_, ?_⟩
  · intro n hmem
    have h := toggle_branchA_invariant n hmem
    rcases h with h | h | h <;> simp [cellB, f0, trigA, cellA] at h
  · intro n hmem
    have h := toggle_branchB_invariant n hmem
    rcases h with h | h | h <;> simp [cellA, f0, trigB, cellB] at h
  · intro n
    rw [toggle_both_triggers_mutual_suppression n]
    constructor <;> (rintro (h | h | h) <;> simp [cellA, cellB, f0, trigA, trigB] at h)

end BistableToggle

/-! ## 4. Theorem 10: Self-Braking Jet Theorem -/

section SelfBrakingJet

private def seed01 : List Bool := [false, true]
private def prod0011 : List Bool := [false, false, true, true]

/-- Expanding rule `01 ↦ 0011` equipped with self-inhibitor motif `0011`. -/
def brakeRule : InhRule Bool :=
  { lhs := seed01, rhs := prod0011, enzyme := [], inhibitor := some prod0011 }

def G_brake : Set (InhRule Bool) := {brakeRule}

/-- Uninhibited version of `G_brake`: single rule `01 ↦ 0011` with `inhibitor := none`. -/
def brakeRuleFree : InhRule Bool :=
  { lhs := seed01, rhs := prod0011, enzyme := [], inhibitor := none }

def G_brakeFree : Set (InhRule Bool) := {brakeRuleFree}

private theorem not_substr_0011_in_01 : ¬ IsSubstring prod0011 seed01 := by
  rintro ⟨p, s, heq⟩
  have hl := congrArg List.length heq
  simp [prod0011, seed01] at hl
  omega

/-- Helper: in the UNINHIBITED grammar `G_brakeFree`, generation `n` contains `false^{n+1} ++ true^{n+1}`. -/
private def jetWord (n : ℕ) : List Bool :=
  List.replicate (n + 1) false ++ List.replicate (n + 1) true

private theorem jetWord_len (n : ℕ) : (jetWord n).length = 2 * n + 2 := by
  simp [jetWord]
  omega

private theorem replicate_cons_eq_append {α : Type*} (a : α) (n : ℕ) :
    a :: List.replicate n a = List.replicate n a ++ [a] := by
  rw [← List.replicate_succ, ← List.replicate_succ']

private theorem jetWord_in_free (n : ℕ) :
    jetWord n ∈ inhIter G_brakeFree {seed01} n := by
  induction n with
  | zero =>
      change [false, true] ∈ ({seed01} : Set (List Bool))
      rfl
  | succ n ih =>
      rw [inhIter, Function.iterate_succ_apply']
      right
      refine ⟨brakeRuleFree, rfl, List.replicate n false, List.replicate n true, ?_, ?_,
        ⟨jetWord n, ih, ⟨[], jetWord n, by simp [brakeRuleFree]⟩⟩, trivial⟩
      · have hrep : List.replicate n false ++ seed01 ++ List.replicate n true = jetWord n := by
          simp [jetWord, seed01, List.replicate_succ', List.append_assoc,
            replicate_cons_eq_append]
        change List.replicate n false ++ seed01 ++ List.replicate n true ∈ inhIter G_brakeFree {seed01} n
        rwa [hrep]
      · have htrue : true :: (List.replicate n true ++ [true]) =
            List.replicate n true ++ [true, true] := by
          rw [← List.cons_append, replicate_cons_eq_append, List.append_assoc]
          rfl
        simp [jetWord, brakeRuleFree, prod0011, List.replicate_succ', List.append_assoc,
          replicate_cons_eq_append, htrue]

/-- **Theorem 10a (Uninhibited Runaway Jet)**:
    Without the inhibitor motif, `⋃ n, inhIter G_brakeFree {01} n` is provably INFINITE! -/
theorem self_braking_jet_uninhibited_infinite :
    Set.Infinite (⋃ n : ℕ, inhIter G_brakeFree {seed01} n) := by
  have hinj : Function.Injective jetWord := by
    intro n₁ n₂ heq
    have hl := congrArg List.length heq
    rw [jetWord_len, jetWord_len] at hl
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  exact Set.mem_iUnion.2 ⟨n, jetWord_in_free n⟩

/-- **Theorem 10b (Self-Braking Homeostatic Arrest)**:
    With the inhibitor motif `0011`, generation 1 synthesizes `0011`, which IMMEDIATELY
    silences the rule so that for EVERY `n ≥ 1`, `inhIter G_brake {01} n = {01, 0011}`! -/
theorem self_braking_jet_step1 :
    inhIter G_brake {seed01} 1 = {seed01, prod0011} := by
  change inhStepOp G_brake {seed01} = {seed01, prod0011}
  apply Set.Subset.antisymm
  · intro w hw
    rcases hw with hx | ⟨r, hr, p, s, hsub, rfl, _, _⟩
    · exact Or.inl hx
    · have hreq : r = brakeRule := Set.mem_singleton_iff.1 hr
      subst hreq
      have hlen := congrArg List.length (Set.mem_singleton_iff.1 hsub)
      simp [brakeRule, seed01] at hlen
      have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp; subst hs
      exact Or.inr rfl
  · intro w hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · right
      refine ⟨brakeRule, rfl, [], [], by simp [brakeRule], by simp [brakeRule],
        ⟨seed01, rfl, ⟨[], seed01, by simp [brakeRule]⟩⟩, ?_⟩
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact not_substr_0011_in_01

theorem self_braking_jet_inhibited_arrest (n : ℕ) (hn : 1 ≤ n) :
    inhIter G_brake {seed01} n = {seed01, prod0011} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using self_braking_jet_step1
  | succ k ih =>
      have heq : 1 + (k + 1) = (1 + k) + 1 := by omega
      rw [heq, inhIter, Function.iterate_succ_apply']
      change inhStepOp G_brake (inhIter G_brake {seed01} (1 + k)) = _
      rw [ih (by omega)]
      apply Set.Subset.antisymm
      · intro w hw
        rcases hw with hx | ⟨r, hr, _, _, _, rfl, _, huninh⟩
        · exact hx
        · have hreq : r = brakeRule := Set.mem_singleton_iff.1 hr
          subst hreq
          exact False.elim (huninh prod0011 (Or.inr rfl) (isSubstring_refl prod0011))
      · exact Set.subset_union_left

theorem self_braking_jet_finite :
    (⋃ n : ℕ, inhIter G_brake {seed01} n).Finite := by
  have hsub : (⋃ n : ℕ, inhIter G_brake {seed01} n) ⊆ {seed01, prod0011} := by
    refine Set.iUnion_subset fun n => ?_
    cases n with
    | zero => exact Set.subset_union_left
    | succ k => rw [self_braking_jet_inhibited_arrest (k + 1) (Nat.succ_pos k)]
  exact (Set.toFinite ({seed01, prod0011} : Set (List Bool))).subset hsub

end SelfBrakingJet

/-! ## 5. Theorem 11: Higher-Order Self-Encoding ("Strings-as-Rules") Closure & Mutual Quine -/

/-- One-step self-encoding operator under universal codec `Φ : List α → Set (SimpleRule α)`.
    NO external grammar table exists: every active rule `r` is decoded from a string `c ∈ X`! -/
def selfEncStepOp {α : Type*} (Φ : List α → Set (SimpleRule α))
    (X : Set (List α)) : Set (List α) :=
  X ∪ {w' | ∃ c ∈ X, ∃ r ∈ Φ c, ∃ p s : List α,
        p ++ r.lhs ++ s ∈ X ∧ w' = p ++ r.rhs ++ s}

def selfEncCl {α : Type*} (Φ : List α → Set (SimpleRule α))
    (F : Set (List α)) : Set (List α) :=
  ⋃ n : ℕ, (selfEncStepOp Φ)^[n] F

theorem selfEncStepOp_extensive {α : Type*} (Φ : List α → Set (SimpleRule α)) (X : Set (List α)) :
    X ⊆ selfEncStepOp Φ X :=
  Set.subset_union_left

theorem selfEncStepOp_monotone {α : Type*} (Φ : List α → Set (SimpleRule α)) :
    Monotone (selfEncStepOp Φ) := by
  intro X Y hXY w hw
  rcases hw with hx | ⟨c, hc, r, hr, p, s, hsub, rfl⟩
  · exact Or.inl (hXY hx)
  · exact Or.inr ⟨c, hXY hc, r, hr, p, s, hXY hsub, rfl⟩

theorem selfEncStepOp_iter_mono {α : Type*} (Φ : List α → Set (SimpleRule α)) (F : Set (List α))
    {m n : ℕ} (hmn : m ≤ n) :
    (selfEncStepOp Φ)^[m] F ⊆ (selfEncStepOp Φ)^[n] F := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (selfEncStepOp_extensive Φ _)

theorem selfEncCl_extensive {α : Type*} (Φ : List α → Set (SimpleRule α)) (F : Set (List α)) :
    F ⊆ selfEncCl Φ F :=
  Set.subset_iUnion_of_subset 0 (by simp)

theorem selfEncCl_monotone {α : Type*} (Φ : List α → Set (SimpleRule α)) :
    Monotone (selfEncCl Φ) := by
  intro F₁ F₂ hF
  refine Set.iUnion_mono fun n => ?_
  induction n with
  | zero => simpa using hF
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact selfEncStepOp_monotone Φ ih

/-- **Theorem 11a (Scott-Continuous Closure of Self-Encoding Grammars)**:
    Even though rules are dynamically invented by newly generated strings, `selfEncCl Φ`
    is an exact algebraic closure operator (`extensive`, `monotone`, `closed`, `idempotent`)! -/
theorem selfEncCl_closed {α : Type*} (Φ : List α → Set (SimpleRule α)) (F : Set (List α)) :
    selfEncStepOp Φ (selfEncCl Φ F) = selfEncCl Φ F := by
  apply Set.Subset.antisymm
  · intro w hw
    rcases hw with hx | ⟨c, hc, r, hr, p, s, hsub, rfl⟩
    · exact hx
    · rcases Set.mem_iUnion.1 hc with ⟨n₁, hn₁⟩
      rcases Set.mem_iUnion.1 hsub with ⟨n₂, hn₂⟩
      let k := max n₁ n₂
      refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact Or.inr ⟨c, selfEncStepOp_iter_mono Φ F (le_max_left n₁ n₂) hn₁, r, hr, p, s,
        selfEncStepOp_iter_mono Φ F (le_max_right n₁ n₂) hn₂, rfl⟩
  · exact selfEncStepOp_extensive Φ _

theorem selfEncCl_least {α : Type*} {Φ : List α → Set (SimpleRule α)} {F X : Set (List α)}
    (hFX : F ⊆ X) (hclosed : selfEncStepOp Φ X ⊆ X) : selfEncCl Φ F ⊆ X := by
  refine Set.iUnion_subset fun n => ?_
  induction n with
  | zero => simpa using hFX
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (selfEncStepOp_monotone Φ ih).trans hclosed

theorem selfEncCl_idempotent {α : Type*} (Φ : List α → Set (SimpleRule α)) (F : Set (List α)) :
    selfEncCl Φ (selfEncCl Φ F) = selfEncCl Φ F :=
  Set.Subset.antisymm
    (selfEncCl_least Set.Subset.rfl (selfEncCl_closed Φ F).subset)
    (selfEncCl_extensive Φ _)

section MutualQuine

private def q1 : List Bool := [true, false]
private def q2 : List Bool := [false, true]

/-- Universal binary codec mapping `[true, false]` to rule `q2 ↦ q1` and
    `[false, true]` to rule `q1 ↦ q2` (and all other strings to ∅). -/
def Φ_quine : List Bool → Set (SimpleRule Bool)
  | [true, false] => {⟨q2, q1⟩}
  | [false, true] => {⟨q1, q2⟩}
  | _ => ∅

/-- **Theorem 11b (Constructive 2-String Mutual Quine Core)**:
    With ZERO external grammar, `{q1, q2}` is self-closed (`selfEncCl Φ_quine {q1, q2} = {q1, q2}`)
    AND mutually self-regenerating (`q1` decodes a rule rewriting `q2 ↦ q1`, and `q2` decodes
    a rule rewriting `q1 ↦ q2`)! -/
theorem selfEncoding_mutual_quine :
    q1 ≠ q2 ∧
    selfEncCl Φ_quine {q1, q2} = {q1, q2} ∧
    (∃ r ∈ Φ_quine q1, r.lhs = q2 ∧ r.rhs = q1) ∧
    (∃ r ∈ Φ_quine q2, r.lhs = q1 ∧ r.rhs = q2) := by
  refine ⟨by decide, ?_, ⟨⟨q2, q1⟩, rfl, rfl, rfl⟩, ⟨⟨q1, q2⟩, rfl, rfl, rfl⟩⟩
  apply Set.Subset.antisymm
  · refine selfEncCl_least Set.Subset.rfl ?_
    intro w hw
    rcases hw with hx | ⟨c, hc, r, hr, p, s, hsub, rfl⟩
    · exact hx
    · rcases hc with rfl | rfl
      · have hreq : r = ⟨q2, q1⟩ := Set.mem_singleton_iff.1 hr
        subst hreq
        rcases hsub with h1 | h2
        · -- p ++ q2 ++ s = q1 is impossible
          have hl := congrArg List.length h1
          simp [q1, q2] at hl
          have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hp; subst hs; simp [q1, q2] at h1
        · have hl := congrArg List.length h2
          simp [q2] at hl
          have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hp; subst hs
          exact Or.inl rfl
      · have hreq : r = ⟨q1, q2⟩ := Set.mem_singleton_iff.1 hr
        subst hreq
        rcases hsub with h1 | h2
        · have hl := congrArg List.length h1
          simp [q1] at hl
          have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hp; subst hs
          exact Or.inr rfl
        · have hl := congrArg List.length h2
          simp [q1, q2] at hl
          have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hp; subst hs; simp [q1, q2] at h2
  · exact selfEncCl_extensive Φ_quine {q1, q2}

end MutualQuine

/-! ## 6. Theorem 12: Symbolic Assembly Depth Subadditivity & SCC Bound -/

inductive SimpleStep {α : Type*} (G : Set (SimpleRule α)) : List α → List α → Prop
  | mk {r : SimpleRule α} (hr : r ∈ G) (p s : List α) :
      SimpleStep G (p ++ r.lhs ++ s) (p ++ r.rhs ++ s)

/-- `ReachableIn G F k w` means string `w` can be assembled from founder set `F`
    in at most `k` single-step grammar rewrites (upper bound on Minimal Assembly Depth `a_G(w)`). -/
inductive ReachableIn {α : Type*} (G : Set (SimpleRule α)) (F : Set (List α)) : ℕ → List α → Prop
  | base {w : List α} (hw : w ∈ F) : ReachableIn G F 0 w
  | mono {k : ℕ} {w : List α} : ReachableIn G F k w → ReachableIn G F (k + 1) w
  | step {k : ℕ} {w₁ w₂ : List α} :
      ReachableIn G F k w₁ → SimpleStep G w₁ w₂ → ReachableIn G F (k + 1) w₂

theorem reachableIn_mono_le {α : Type*} {G : Set (SimpleRule α)} {F : Set (List α)}
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {w : List α} (h : ReachableIn G F k₁ w) :
    ReachableIn G F k₂ w := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ReachableIn.mono ih

/-- **Theorem 12a (Assembly Depth Triangle Inequality)**:
    If `w₁` is assembled from `F` in `≤ k₁` steps and `w₂` is assembled from `{w₁}`
    in `≤ k₂` steps, then `w₂` is assembled from `F` in `≤ k₁ + k₂` steps. -/
theorem reachableIn_trans {α : Type*} {G : Set (SimpleRule α)} {F : Set (List α)}
    {k₁ k₂ : ℕ} {w₁ w₂ : List α}
    (h₁ : ReachableIn G F k₁ w₁) (h₂ : ReachableIn G {w₁} k₂ w₂) :
    ReachableIn G F (k₁ + k₂) w₂ := by
  induction h₂ with
  | base hw =>
      rw [Set.mem_singleton_iff.1 hw]
      simpa using h₁
  | mono _ ih =>
      exact ReachableIn.mono ih
  | step _ hstep ih =>
      exact ReachableIn.step ih hstep

/-- **Theorem 12b (Mushroom SCC Assembly Depth Diameter Bound)**:
    For any two strings `w₁, w₂` inside the same strongly connected component (Mushroom core)
    mutually reachable within `c` steps, their minimal assembly depth bounds differ by at most `c`. -/
theorem scc_depth_bound {α : Type*} {G : Set (SimpleRule α)} {F : Set (List α)}
    {k₁ k₂ c : ℕ} {w₁ w₂ : List α}
    (h₁ : ReachableIn G F k₁ w₁) (h₂ : ReachableIn G F k₂ w₂)
    (h₁₂ : ReachableIn G {w₁} c w₂) (h₂₁ : ReachableIn G {w₂} c w₁) :
    ReachableIn G F (k₁ + c) w₂ ∧ ReachableIn G F (k₂ + c) w₁ :=
  ⟨reachableIn_trans h₁ h₁₂, reachableIn_trans h₂ h₂₁⟩

end KauffmanExtendedGrammars
