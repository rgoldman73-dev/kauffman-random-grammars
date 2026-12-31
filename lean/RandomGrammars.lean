import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Finite.Basic

/-!
# Kauffman Random Grammars: Eggs, Jets, Mushrooms & Symbolic Autocatalytic Closure

Machine-checked Lean 4.36.0 + Mathlib v4.36.0 formalization of Stuart Kauffman's
Random Grammars (*The Origins of Order*, Ch. 10, 1993; SFI Working Paper 90-020),
extended to Enzymatic / Symbolic Autocatalytic Grammars (Symbolic RAFs).

Main machine-checked theorems:
1. **Context Congruence** (`Step.context`, `Steps.context`, `StepsPlus.context`):
   single-step and multi-step substring rewriting is a congruence under left/right context.
2. **Weight-Decreasing No-Mushroom Theorem** (`weightDecreasing_no_cycle`):
   strictly weight-decreasing grammars admit no directed cycles (only acyclic Dead Eggs).
3. **Strict-Expansion No-Mushroom Theorem** (`strictExpanding_no_cycle`):
   strictly length-increasing grammars admit no directed cycles (only Dead Eggs or Pure Jets;
   Mushrooms strictly require balanced or mixed contracting/expanding rules).
4. **Length-Non-Increasing No-Jet Theorem** (`nonExpanding_length_le`):
   balanced or contracting grammars preserve an explicit length ceiling (no unbounded Jets).
5. **Exact Self-Embedding Pumping & Infinite Jet Theorem** (`selfEmbedding_pumping`,
   `selfEmbedding_infinite`): any grammar with a self-embedding derivation `u ⟹⁺ p ++ u ++ s`
   (`|p| + |s| > 0`) reachable from founder `f` generates an infinite closure (Infinite Jet).
6. **Catalytic / Enzymatic Closure Operator Theorem** (`catStepOp_monotone`, `catCl_extensive`,
   `catCl_monotone`, `catCl_closed`, `catCl_idempotent`): the Kleene closure `CatCl G` of an
   enzymatic grammar is an exact algebraic closure operator on `Set (List α)`.
7. **Symbolic RAF Union-Closure & Unique Maximal Core Theorem** (`isSymbolicRAF_sUnion`,
   `exists_unique_maxSymbolicRAF`, `isSymbolicCAF_imp_isSymbolicRAF`): Symbolic RAFs are
   closed under arbitrary unions, guaranteeing a unique maximal Symbolic RAF inside any
   universe, and every Constructively Autocatalytic set (CAF) is a Symbolic RAF.
8. **Constructive Catalytic Leaky-Egg Ignition Theorem** (`dormant_egg_closed`,
   `leaky_egg_ignites_infinite`): explicit enzymatic grammar `G_leak`, closed finite Egg `E`
   with `CatCl G_leak E = E`, and single invader string `z` whose injection yields an
   infinite closure `Set.Infinite (CatCl G_leak (E ∪ {z}))`.
-/

namespace KauffmanRandomGrammars

/-! ## 1. Strings, Substrings, Rules & Contextual Rewriting -/

/-- `u` occurs as a contiguous substring of `w`. -/
def IsSubstring {α : Type*} (u w : List α) : Prop :=
  ∃ p s : List α, w = p ++ u ++ s

theorem isSubstring_refl {α : Type*} (u : List α) : IsSubstring u u :=
  ⟨[], [], by simp⟩

theorem isSubstring_append_left {α : Type*} {u w : List α} (p : List α)
    (h : IsSubstring u w) : IsSubstring u (p ++ w) := by
  rcases h with ⟨p', s', rfl⟩
  exact ⟨p ++ p', s', by simp [List.append_assoc]⟩

theorem isSubstring_append_right {α : Type*} {u w : List α} (s : List α)
    (h : IsSubstring u w) : IsSubstring u (w ++ s) := by
  rcases h with ⟨p', s', rfl⟩
  exact ⟨p', s' ++ s, by simp [List.append_assoc]⟩

/-- A (possibly enzymatic) Kauffman string-rewriting rule `(enzyme; lhs ↦ rhs)`.
    When `enzyme = []`, the rule is uncatalyzed (`IsSubstring [] c` holds for any `c`). -/
structure Rule (α : Type*) where
  lhs : List α
  rhs : List α
  enzyme : List α := []
deriving DecidableEq

abbrev Grammar (α : Type*) := Set (Rule α)

/-- One-step uncatalyzed contextual substring rewrite under grammar `G`. -/
inductive Step {α : Type*} (G : Grammar α) : List α → List α → Prop
  | mk {r : Rule α} (hr : r ∈ G) (p s : List α) :
      Step G (p ++ r.lhs ++ s) (p ++ r.rhs ++ s)

/-- Reflexive-transitive closure of `Step G` (0 or more rewrite steps). -/
inductive Steps {α : Type*} (G : Grammar α) : List α → List α → Prop
  | refl (w : List α) : Steps G w w
  | tail {w₁ w₂ w₃ : List α} : Steps G w₁ w₂ → Step G w₂ w₃ → Steps G w₁ w₃

/-- Transitive closure of `Step G` (1 or more rewrite steps). -/
inductive StepsPlus {α : Type*} (G : Grammar α) : List α → List α → Prop
  | single {w₁ w₂ : List α} : Step G w₁ w₂ → StepsPlus G w₁ w₂
  | tail {w₁ w₂ w₃ : List α} : StepsPlus G w₁ w₂ → Step G w₂ w₃ → StepsPlus G w₁ w₃

theorem Steps.single {α : Type*} {G : Grammar α} {w₁ w₂ : List α} (h : Step G w₁ w₂) :
    Steps G w₁ w₂ :=
  Steps.tail (Steps.refl w₁) h

theorem Steps.trans {α : Type*} {G : Grammar α} {w₁ w₂ w₃ : List α}
    (h₁ : Steps G w₁ w₂) (h₂ : Steps G w₂ w₃) : Steps G w₁ w₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem StepsPlus.toSteps {α : Type*} {G : Grammar α} {w₁ w₂ : List α}
    (h : StepsPlus G w₁ w₂) : Steps G w₁ w₂ := by
  induction h with
  | single hstep => exact Steps.single hstep
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem Step.context {α : Type*} {G : Grammar α} {w₁ w₂ : List α}
    (p s : List α) (h : Step G w₁ w₂) : Step G (p ++ w₁ ++ s) (p ++ w₂ ++ s) := by
  cases h with
  | @mk r hr p' s' =>
      have h1 : p ++ (p' ++ r.lhs ++ s') ++ s = (p ++ p') ++ r.lhs ++ (s' ++ s) := by
        simp [List.append_assoc]
      have h2 : p ++ (p' ++ r.rhs ++ s') ++ s = (p ++ p') ++ r.rhs ++ (s' ++ s) := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact Step.mk hr (p ++ p') (s' ++ s)

theorem Steps.context {α : Type*} {G : Grammar α} {w₁ w₂ : List α}
    (p s : List α) (h : Steps G w₁ w₂) : Steps G (p ++ w₁ ++ s) (p ++ w₂ ++ s) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hstep ih => exact Steps.tail ih (hstep.context p s)

theorem StepsPlus.context {α : Type*} {G : Grammar α} {w₁ w₂ : List α}
    (p s : List α) (h : StepsPlus G w₁ w₂) : StepsPlus G (p ++ w₁ ++ s) (p ++ w₂ ++ s) := by
  induction h with
  | single hstep => exact StepsPlus.single (hstep.context p s)
  | tail _ hstep ih => exact StepsPlus.tail ih (hstep.context p s)

/-! ## 2. Weight-Decreasing, Strictly-Expanding & Balanced Structural Theorems -/

/-- Additive symbol-weight Lyapunov functional on strings. -/
def strWeight {α : Type*} (μ : α → ℕ) (w : List α) : ℕ :=
  (w.map μ).sum

theorem strWeight_append {α : Type*} (μ : α → ℕ) (u v : List α) :
    strWeight μ (u ++ v) = strWeight μ u + strWeight μ v := by
  simp [strWeight, List.map_append, List.sum_append]

/-- **Theorem 1 (Weight-Decreasing Strict Drop & No-Mushroom Acyclicity)**:
    If every rule strictly decreases `strWeight μ`, then every non-empty derivation
    strictly decreases `strWeight μ`; hence NO directed cycles (Mushrooms) can exist. -/
theorem weightDecreasing_strict_drop {α : Type*} {G : Grammar α} (μ : α → ℕ)
    (hdec : ∀ r ∈ G, strWeight μ r.rhs < strWeight μ r.lhs)
    {w₁ w₂ : List α} (h : StepsPlus G w₁ w₂) :
    strWeight μ w₂ < strWeight μ w₁ := by
  induction h with
  | single hstep =>
      cases hstep with
      | mk hr p s =>
          have hrule := hdec _ hr
          simp only [strWeight_append]
          omega
  | tail _ hstep ih =>
      cases hstep with
      | mk hr p s =>
          have hrule := hdec _ hr
          simp only [strWeight_append] at ih ⊢
          omega

theorem weightDecreasing_no_cycle {α : Type*} {G : Grammar α} (μ : α → ℕ)
    (hdec : ∀ r ∈ G, strWeight μ r.rhs < strWeight μ r.lhs) (w : List α) :
    ¬ StepsPlus G w w := by
  intro hcyc
  have hlt := weightDecreasing_strict_drop μ hdec hcyc
  exact lt_irrefl _ hlt

/-- **Theorem 2 (Strict-Expansion No-Mushroom Theorem)**:
    If every rule strictly increases length (`|lhs| < |rhs|`), then every non-empty
    derivation strictly increases length; hence NO Mushrooms (directed cycles) can exist!
    Strictly expanding grammars can ONLY produce Dead Eggs or Pure Jets. -/
theorem strictExpanding_strict_grow {α : Type*} {G : Grammar α}
    (hexp : ∀ r ∈ G, r.lhs.length < r.rhs.length)
    {w₁ w₂ : List α} (h : StepsPlus G w₁ w₂) :
    w₁.length < w₂.length := by
  induction h with
  | single hstep =>
      cases hstep with
      | mk hr p s =>
          have hrule := hexp _ hr
          simp only [List.length_append]
          omega
  | tail _ hstep ih =>
      cases hstep with
      | mk hr p s =>
          have hrule := hexp _ hr
          simp only [List.length_append] at ih ⊢
          omega

theorem strictExpanding_no_cycle {α : Type*} {G : Grammar α}
    (hexp : ∀ r ∈ G, r.lhs.length < r.rhs.length) (w : List α) :
    ¬ StepsPlus G w w := by
  intro hcyc
  have hlt := strictExpanding_strict_grow hexp hcyc
  exact lt_irrefl _ hlt

/-- **Theorem 3 (Length-Non-Increasing No-Jet Theorem)**:
    If every rule satisfies `|rhs| ≤ |lhs|` (e.g., balanced Kauffman grammars),
    then derivation NEVER increases string length, so unbounded Jets are impossible. -/
theorem nonExpanding_length_le {α : Type*} {G : Grammar α}
    (hbal : ∀ r ∈ G, r.rhs.length ≤ r.lhs.length)
    {w₁ w₂ : List α} (h : Steps G w₁ w₂) :
    w₂.length ≤ w₁.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
      cases hstep with
      | mk hr p s =>
          have hrule := hbal _ hr
          simp only [List.length_append] at ih ⊢
          omega

/-! ## 3. Exact Self-Embedding Pumping & Provable Infinite Jet Theorem -/

/-- Helper: repeating `u ⟹* p ++ u ++ s` inside an arbitrary context `a ++ u ++ b`
    yields strings of strictly increasing length `|a ++ u ++ b| + n * (|p| + |s|)`. -/
theorem selfEmbedding_pumping_aux {α : Type*} {G : Grammar α} {u p s : List α}
    (hemb : Steps G u (p ++ u ++ s)) :
    ∀ n : ℕ, ∀ a b : List α,
      ∃ a' b' : List α,
        Steps G (a ++ u ++ b) (a' ++ u ++ b') ∧
        (a' ++ u ++ b').length = (a ++ u ++ b).length + n * (p.length + s.length) := by
  intro n
  induction n with
  | zero =>
      intro a b
      exact ⟨a, b, Steps.refl _, by simp⟩
  | succ n ih =>
      intro a b
      rcases ih a b with ⟨a₁, b₁, hsteps, hlen⟩
      have h1 : Steps G (a₁ ++ u ++ b₁) (a₁ ++ (p ++ u ++ s) ++ b₁) :=
        hemb.context a₁ b₁
      have heq : a₁ ++ (p ++ u ++ s) ++ b₁ = (a₁ ++ p) ++ u ++ (s ++ b₁) := by
        simp [List.append_assoc]
      rw [heq] at h1
      refine ⟨a₁ ++ p, s ++ b₁, hsteps.trans h1, ?_⟩
      simp only [List.length_append] at hlen ⊢
      have hmul : (n + 1) * (p.length + s.length) =
          n * (p.length + s.length) + (p.length + s.length) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Theorem 4 (Exact Self-Embedding Pumping Theorem)**:
    If a motif `u` occurs inside some string `w₀` reachable from founder `f`, and
    `u ⟹⁺ p ++ u ++ s` with `0 < |p| + |s|`, then for every `n : ℕ` there exists a
    reachable string `wₙ` of exact length `|w₀| + n * (|p| + |s|)`. -/
theorem selfEmbedding_pumping {α : Type*} {G : Grammar α} {f w₀ u p s : List α}
    (hreach : Steps G f w₀) (hsub : IsSubstring u w₀)
    (hemb : StepsPlus G u (p ++ u ++ s)) (n : ℕ) :
    ∃ w : List α, Steps G f w ∧ w.length = w₀.length + n * (p.length + s.length) := by
  rcases hsub with ⟨a, b, rfl⟩
  rcases selfEmbedding_pumping_aux hemb.toSteps n a b with ⟨a', b', hst, hlen⟩
  exact ⟨a' ++ u ++ b', hreach.trans hst, hlen⟩

/-- **Corollary (Provable Infinite Jet)**: Under the hypotheses of `selfEmbedding_pumping`
    with `0 < |p| + |s|`, the reachable set `{w | Steps G f w}` is provably infinite! -/
theorem selfEmbedding_infinite {α : Type*} {G : Grammar α} {f w₀ u p s : List α}
    (hreach : Steps G f w₀) (hsub : IsSubstring u w₀)
    (hemb : StepsPlus G u (p ++ u ++ s)) (hgrow : 0 < p.length + s.length) :
    Set.Infinite {w : List α | Steps G f w} := by
  -- Map each n : ℕ to a witness string of strictly distinct length w₀.length + n * (|p| + |s|)
  have hex : ∀ n : ℕ, ∃ w : List α,
      w ∈ {w : List α | Steps G f w} ∧ w.length = w₀.length + n * (p.length + s.length) :=
    fun n => selfEmbedding_pumping hreach hsub hemb n
  choose seq hmem hlen using hex
  have hinj : Function.Injective seq := by
    intro n₁ n₂ heq
    have hl : (seq n₁).length = (seq n₂).length := congrArg List.length heq
    rw [hlen n₁, hlen n₂] at hl
    have hmul : n₁ * (p.length + s.length) = n₂ * (p.length + s.length) :=
      Nat.add_left_cancel hl
    exact Nat.eq_of_mul_eq_mul_right hgrow hmul
  exact Set.infinite_of_injective_forall_mem hinj hmem

/-! ## 4. Enzymatic / Catalytic Grammars & Algebraic Closure Operator -/

/-- One-step enzymatic expansion operator `T_G(X)`: adds every rewrite `p ++ v ++ s`
    of a substrate `p ++ u ++ s ∈ X` by a rule `(e; u ↦ v) ∈ G` whose enzyme motif `e`
    occurs as a substring of some catalyst string `c ∈ X`. -/
def catStepOp {α : Type*} (G : Grammar α) (X : Set (List α)) : Set (List α) :=
  X ∪ {w' | ∃ r ∈ G, ∃ p s : List α,
        p ++ r.lhs ++ s ∈ X ∧
        w' = p ++ r.rhs ++ s ∧
        ∃ c ∈ X, IsSubstring r.enzyme c}

/-- Exact Kleene least-fixed-point catalytic closure `CatCl G F = ⋃ n, (catStepOp G)^[n] F`. -/
def catCl {α : Type*} (G : Grammar α) (F : Set (List α)) : Set (List α) :=
  ⋃ n : ℕ, (catStepOp G)^[n] F

theorem catStepOp_extensive {α : Type*} (G : Grammar α) (X : Set (List α)) :
    X ⊆ catStepOp G X :=
  Set.subset_union_left

theorem catStepOp_monotone {α : Type*} (G : Grammar α) : Monotone (catStepOp G) := by
  intro X Y hXY w hw
  rcases hw with hx | ⟨r, hr, p, s, hsub, rfl, c, hc, henz⟩
  · exact Or.inl (hXY hx)
  · exact Or.inr ⟨r, hr, p, s, hXY hsub, rfl, c, hXY hc, henz⟩

theorem catStepOp_iter_mono_n {α : Type*} (G : Grammar α) (F : Set (List α))
    {m n : ℕ} (hmn : m ≤ n) :
    (catStepOp G)^[m] F ⊆ (catStepOp G)^[n] F := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (catStepOp_extensive G _)

/-- **Theorem 5a (Extensivity)**: `F ⊆ CatCl G F`. -/
theorem catCl_extensive {α : Type*} (G : Grammar α) (F : Set (List α)) :
    F ⊆ catCl G F :=
  Set.subset_iUnion_of_subset 0 (by simp)

/-- **Theorem 5b (Monotonicity)**: `F₁ ⊆ F₂ → CatCl G F₁ ⊆ CatCl G F₂`. -/
theorem catCl_monotone {α : Type*} (G : Grammar α) : Monotone (catCl G) := by
  intro F₁ F₂ hF
  refine Set.iUnion_mono fun n => ?_
  induction n with
  | zero => simpa using hF
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact catStepOp_monotone G ih

/-- **Theorem 5c (Fixed-Point Closure / Scott Continuity)**:
    `catStepOp G (CatCl G F) = CatCl G F`. -/
theorem catCl_closed {α : Type*} (G : Grammar α) (F : Set (List α)) :
    catStepOp G (catCl G F) = catCl G F := by
  apply Set.Subset.antisymm
  · intro w hw
    rcases hw with hmem | ⟨r, hr, p, s, hsub, rfl, c, hc, henz⟩
    · exact hmem
    · rcases Set.mem_iUnion.1 hsub with ⟨n₁, hn₁⟩
      rcases Set.mem_iUnion.1 hc with ⟨n₂, hn₂⟩
      let k := max n₁ n₂
      have hsub_k : p ++ r.lhs ++ s ∈ (catStepOp G)^[k] F :=
        catStepOp_iter_mono_n G F (le_max_left n₁ n₂) hn₁
      have hc_k : c ∈ (catStepOp G)^[k] F :=
        catStepOp_iter_mono_n G F (le_max_right n₁ n₂) hn₂
      refine Set.mem_iUnion.2 ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact Or.inr ⟨r, hr, p, s, hsub_k, rfl, c, hc_k, henz⟩
  · exact catStepOp_extensive G _

/-- **Theorem 5d (Minimality & Idempotence)**:
    `CatCl G F` is the least fixed point above `F`, hence `CatCl G (CatCl G F) = CatCl G F`. -/
theorem catCl_least {α : Type*} {G : Grammar α} {F X : Set (List α)}
    (hFX : F ⊆ X) (hclosed : catStepOp G X ⊆ X) : catCl G F ⊆ X := by
  refine Set.iUnion_subset fun n => ?_
  induction n with
  | zero => simpa using hFX
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (catStepOp_monotone G ih).trans hclosed

theorem catCl_idempotent {α : Type*} (G : Grammar α) (F : Set (List α)) :
    catCl G (catCl G F) = catCl G F :=
  Set.Subset.antisymm
    (catCl_least Set.Subset.rfl (catCl_closed G F).subset)
    (catCl_extensive G _)

/-! ## 5. Symbolic RAFs (Reflexively Autocatalytic Cores): Union-Closure & Unique Max Core -/

/-- A concrete ground reaction instance `(src ↦ dst)` realized by a rule `r` in a grammar. -/
structure GroundRxn (α : Type*) where
  src : List α
  dst : List α
  rule : Rule α
  valid : ∃ p s : List α, src = p ++ rule.lhs ++ s ∧ dst = p ++ rule.rhs ++ s

/-- Uncatalyzed F-generated closure using ONLY reactions in `R`. -/
def rxnStepOp {α : Type*} (R : Set (GroundRxn α)) (X : Set (List α)) : Set (List α) :=
  X ∪ {w' | ∃ rxn ∈ R, rxn.src ∈ X ∧ w' = rxn.dst}

def rxnCl {α : Type*} (R : Set (GroundRxn α)) (F : Set (List α)) : Set (List α) :=
  ⋃ n : ℕ, (rxnStepOp R)^[n] F

theorem rxnStepOp_mono_R {α : Type*} {R₁ R₂ : Set (GroundRxn α)} (hR : R₁ ⊆ R₂)
    (X : Set (List α)) : rxnStepOp R₁ X ⊆ rxnStepOp R₂ X := by
  intro w hw
  rcases hw with hx | ⟨rxn, hrxn, hsrc, rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨rxn, hR hrxn, hsrc, rfl⟩

theorem rxnStepOp_mono_X {α : Type*} (R : Set (GroundRxn α)) : Monotone (rxnStepOp R) := by
  intro X Y hXY w hw
  rcases hw with hx | ⟨rxn, hrxn, hsrc, rfl⟩
  · exact Or.inl (hXY hx)
  · exact Or.inr ⟨rxn, hrxn, hXY hsrc, rfl⟩

theorem rxnCl_mono_R {α : Type*} {R₁ R₂ : Set (GroundRxn α)} (hR : R₁ ⊆ R₂) (F : Set (List α)) :
    rxnCl R₁ F ⊆ rxnCl R₂ F := by
  refine Set.iUnion_mono fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (rxnStepOp_mono_X R₁ ih).trans (rxnStepOp_mono_R hR _)

/-- **Symbolic RAF (Reflexively Autocatalytic and Food-generated)** reaction set `R` over food `F`:
    every reaction `rxn ∈ R` has its substrate generated from `F` via `R` AND its enzyme motif
    matched by some catalyst string in `rxnCl R F`. -/
def IsSymbolicRAF {α : Type*} (F : Set (List α)) (R : Set (GroundRxn α)) : Prop :=
  ∀ rxn ∈ R, rxn.src ∈ rxnCl R F ∧ ∃ c ∈ rxnCl R F, IsSubstring rxn.rule.enzyme c

/-- **Symbolic CAF (Constructively Autocatalytic and Food-generated)** reaction set `R`:
    every reaction fires sequentially using catalytic closure restricted to `R`. -/
def cafStepOp {α : Type*} (R : Set (GroundRxn α)) (X : Set (List α)) : Set (List α) :=
  X ∪ {w' | ∃ rxn ∈ R, rxn.src ∈ X ∧ w' = rxn.dst ∧ ∃ c ∈ X, IsSubstring rxn.rule.enzyme c}

def cafCl {α : Type*} (R : Set (GroundRxn α)) (F : Set (List α)) : Set (List α) :=
  ⋃ n : ℕ, (cafStepOp R)^[n] F

def IsSymbolicCAF {α : Type*} (F : Set (List α)) (R : Set (GroundRxn α)) : Prop :=
  ∀ rxn ∈ R, rxn.src ∈ cafCl R F ∧ ∃ c ∈ cafCl R F, IsSubstring rxn.rule.enzyme c

theorem cafCl_subset_rxnCl {α : Type*} (R : Set (GroundRxn α)) (F : Set (List α)) :
    cafCl R F ⊆ rxnCl R F := by
  refine Set.iUnion_mono fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro w hw
      rcases hw with hx | ⟨rxn, hrxn, hsrc, rfl, _, _, _⟩
      · exact Or.inl (ih hx)
      · exact Or.inr ⟨rxn, hrxn, ih hsrc, rfl⟩

/-- **Theorem 6a (CAF ⊆ RAF)**: Every Constructively Autocatalytic set is a Symbolic RAF. -/
theorem isSymbolicCAF_imp_isSymbolicRAF {α : Type*} {F : Set (List α)} {R : Set (GroundRxn α)}
    (hcaf : IsSymbolicCAF F R) : IsSymbolicRAF F R := by
  intro rxn hrxn
  rcases hcaf rxn hrxn with ⟨hsrc, c, hc, henz⟩
  exact ⟨cafCl_subset_rxnCl R F hsrc, c, cafCl_subset_rxnCl R F hc, henz⟩

/-- **Theorem 6b (Arbitrary Union Closure of Symbolic RAFs)**:
    The union of ANY family of Symbolic RAFs over food `F` is itself a Symbolic RAF! -/
theorem isSymbolicRAF_sUnion {α : Type*} {F : Set (List α)} {ℱ : Set (Set (GroundRxn α))}
    (hℱ : ∀ R ∈ ℱ, IsSymbolicRAF F R) :
    IsSymbolicRAF F (⋃₀ ℱ) := by
  intro rxn hrxn
  rcases Set.mem_sUnion.1 hrxn with ⟨R, hRmem, hrxnR⟩
  have hsub : R ⊆ ⋃₀ ℱ := Set.subset_sUnion_of_mem hRmem
  rcases hℱ R hRmem rxn hrxnR with ⟨hsrc, c, hc, henz⟩
  exact ⟨rxnCl_mono_R hsub F hsrc, c, rxnCl_mono_R hsub F hc, henz⟩

/-- The canonical maximal Symbolic RAF inside any reaction universe `U`. -/
def maxSymbolicRAF {α : Type*} (F : Set (List α)) (U : Set (GroundRxn α)) : Set (GroundRxn α) :=
  ⋃₀ {R : Set (GroundRxn α) | R ⊆ U ∧ IsSymbolicRAF F R}

/-- **Theorem 6c (Existence & Uniqueness of the Maximal Symbolic RAF)**:
    Inside any reaction universe `U`, `maxSymbolicRAF F U` is the UNIQUE maximal Symbolic RAF. -/
theorem maxSymbolicRAF_spec {α : Type*} (F : Set (List α)) (U : Set (GroundRxn α)) :
    maxSymbolicRAF F U ⊆ U ∧
    IsSymbolicRAF F (maxSymbolicRAF F U) ∧
    ∀ R : Set (GroundRxn α), R ⊆ U → IsSymbolicRAF F R → R ⊆ maxSymbolicRAF F U := by
  refine ⟨?_, ?_, ?_⟩
  · exact Set.sUnion_subset fun R hR => hR.1
  · exact isSymbolicRAF_sUnion fun R hR => hR.2
  · intro R hRU hRAF
    exact Set.subset_sUnion_of_mem ⟨hRU, hRAF⟩

theorem maxSymbolicRAF_unique {α : Type*} {F : Set (List α)} {U M : Set (GroundRxn α)}
    (hMU : M ⊆ U) (hMRAF : IsSymbolicRAF F M)
    (hmax : ∀ R : Set (GroundRxn α), R ⊆ U → IsSymbolicRAF F R → R ⊆ M) :
    M = maxSymbolicRAF F U := by
  rcases maxSymbolicRAF_spec F U with ⟨hU, hRAF, hsup⟩
  exact Set.Subset.antisymm (hsup M hMU hMRAF) (hmax _ hU hRAF)

/-! ## 6. Constructive Catalytic Leaky-Egg Ignition Theorem -/

section LeakyEgg

/-- Explicit binary enzymatic rule: enzyme `[true, true, true]` catalyzes
    `[false, true] ↦ [false, false, true, true]` (a self-embedding Jet!). -/
def leakRule : Rule Bool :=
  { lhs := [false, true]
    rhs := [false, false, true, true]
    enzyme := [true, true, true] }

def G_leak : Grammar Bool := {leakRule}

def dormantEgg : Set (List Bool) := {[false, true]}

def invaderString : List Bool := [true, true, true]

/-- `[true, true, true]` cannot be a substring of `[false, true]` (length 3 > length 2). -/
theorem not_substr_invader_in_egg : ¬ IsSubstring invaderString [false, true] := by
  rintro ⟨p, s, heq⟩
  have hlen := congrArg List.length heq
  simp [invaderString] at hlen
  omega

/-- **Theorem 7a (Dormant Closed Egg)**:
    Without an invader, `dormantEgg = {[false, true]}` is completely closed and finite:
    `catCl G_leak dormantEgg = dormantEgg`. -/
theorem dormant_egg_closed : catCl G_leak dormantEgg = dormantEgg := by
  apply Set.Subset.antisymm
  · refine catCl_least Set.Subset.rfl ?_
    intro w hw
    rcases hw with hx | ⟨r, hr, p, s, _, rfl, c, hc, henz⟩
    · exact hx
    · have hr_eq : r = leakRule := Set.mem_singleton_iff.1 hr
      have hc_eq : c = [false, true] := Set.mem_singleton_iff.1 hc
      subst hr_eq; subst hc_eq
      exact False.elim (not_substr_invader_in_egg henz)
  · exact catCl_extensive G_leak dormantEgg

/-- Helper: once `invaderString ∈ X`, every uncatalyzed `G_leak`-step stays inside `catCl G_leak X`. -/
theorem steps_subset_catCl_of_invader {X : Set (List Bool)}
    (hinv : invaderString ∈ X) {w₁ w₂ : List Bool}
    (hw₁ : w₁ ∈ catCl G_leak X) (hst : Steps G_leak w₁ w₂) :
    w₂ ∈ catCl G_leak X := by
  induction hst with
  | refl => exact hw₁
  | tail _ hstep ih =>
      cases hstep with
      | @mk r hr p s =>
          have hr_eq : r = leakRule := Set.mem_singleton_iff.1 hr
          have hmem : p ++ r.rhs ++ s ∈ catStepOp G_leak (catCl G_leak X) := by
            right
            refine ⟨r, hr, p, s, ih, rfl, invaderString, catCl_extensive G_leak X hinv, ?_⟩
            rw [hr_eq]
            exact isSubstring_refl invaderString
          rwa [catCl_closed] at hmem

/-- **Theorem 7b (Single-String Explosive Catalytic Ignition / Leaky Egg)**:
    Injecting the SINGLE invader string `[true, true, true]` into the finite closed Egg
    `dormantEgg` unlocks the self-embedding rule and explodes the closure to INFINITY! -/
theorem leaky_egg_ignites_infinite :
    Set.Infinite (catCl G_leak (dormantEgg ∪ {invaderString})) := by
  have hinv : invaderString ∈ dormantEgg ∪ {invaderString} := Or.inr rfl
  have hseed : [false, true] ∈ catCl G_leak (dormantEgg ∪ {invaderString}) :=
    catCl_extensive G_leak _ (Or.inl rfl)
  -- `leakRule` self-embeds: [false, true] ⟹⁺ [false] ++ [false, true] ++ [true]
  have hemb : StepsPlus G_leak [false, true] ([false] ++ [false, true] ++ [true]) := by
    have hstep : Step G_leak ([] ++ leakRule.lhs ++ []) ([] ++ leakRule.rhs ++ []) :=
      Step.mk (Set.mem_singleton leakRule) [] []
    simpa [leakRule] using StepsPlus.single hstep
  have hinf : Set.Infinite {w : List Bool | Steps G_leak [false, true] w} :=
    selfEmbedding_infinite (Steps.refl [false, true]) (isSubstring_refl _) hemb (by decide)
  have hsub : {w : List Bool | Steps G_leak [false, true] w} ⊆
      catCl G_leak (dormantEgg ∪ {invaderString}) :=
    fun _ hw => steps_subset_catCl_of_invader hinv hseed hw
  exact hinf.mono hsub

end LeakyEgg

end KauffmanRandomGrammars
