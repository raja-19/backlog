import Mathlib

-- P : 𝒫(ℕ) → [0, 1]
-- P(finite subset) = 0
-- P(ℕ) = 1
-- P is additive

-- Hahn-Banach : X - vector space, Y - subspace
-- L : X → ℝ - convex
-- l : Y → ℝ st. l ≤ L
-- can extend l to X

-- X = bounded sequences of reals
-- Y = sequences have limits
-- L = sup
-- l = lim
-- l' - extended l 

-- A ⊆ ℕ -> l' indicatorA

open lp Topology

@[ext]
structure Z where
  val : ℤ

instance : Add Z where
  add x y := ⟨x.val + y.val⟩

@[simp]
lemma Z.add_val (x y : Z) : (x + y).val = x.val + y.val := rfl

instance : AddSemigroup Z where
  add_assoc (x y z : Z) := by
    ext
    simp
    rw [add_assoc]

/- def Z : Type := sorry -/
/- instance : Add Z where -/
/-   add := -/

abbrev X := ℓ^∞(ℕ)

noncomputable def Y : Submodule ℝ X where
  carrier := {x : X | ∃ a, Filter.Tendsto x.1 .atTop (𝓝 a)}
  add_mem' := sorry
  zero_mem' := sorry
  smul_mem' := sorry

noncomputable def l : X →ₗ.[ℝ] ℝ where
  domain := Y
  toFun.toFun y := y.2.choose
  toFun.map_add' y z := by
    apply tendsto_nhds_unique (y + z).2.choose_spec _
    apply y.2.choose_spec.add
    exact z.2.choose_spec
    
  toFun.map_smul' a y := by
    apply tendsto_nhds_unique (a • y).2.choose_spec _
    exact y.2.choose_spec.const_smul _

noncomputable def L : X → ℝ := (‖·‖)

#check exists_extension_of_le_sublinear

lemma aaa : ∀ (c : ℝ), 0 < c → ∀ (x : X), L (c • x) = c * L x := by
  simp [L, norm_smul]
  grind

lemma bbb : ∀ (x y : X), L (x + y) ≤ L x + L y := by
  simp [L, norm_add_le]

lemma ccc : ∀ (y : Y), l y ≤ L ↑y := by
  intro y
  dsimp [l, L]
  apply le_of_tendsto y.2.choose_spec
  refine .of_forall ?_
  intro n
  trans ‖y.1 n‖ 
  · simp [le_abs]
  · apply lp.norm_apply_le_norm
    simp

#check exists_extension_of_le_sublinear l L aaa bbb ccc

noncomputable def l' := (exists_extension_of_le_sublinear l L aaa bbb ccc).choose

lemma ddd (A : Set ℕ) : A.indicator 1 ∈ X := by
  simp [X]
  apply memℓp_infty
  use 1
  simp [upperBounds]
  intro a
  rw [abs_le]
  constructor
  · apply A.le_indicator_apply <;> simp
  · apply A.indicator_le' <;> simp

  /- constructor -/
  /- · apply indicator_pos -/

  /- simp [-Real.norm_eq_abs] -/
  /- intro a -/
  /- trans ‖(1 : ℝ)‖ -/
  /- · exact norm_indicator_le_norm_self _ _ -/
  /- · simp -/

noncomputable def P (A : Set ℕ) : ℝ := l' ⟨A.indicator 1, ddd A⟩

lemma tmp (A : Set ℕ) (x : ℝ) (h : Filter.Tendsto (A.indicator 1) .atTop (𝓝  x)) :
    P A = x := by
  let y : Y := ⟨⟨_, ddd A⟩, x, h⟩
  have := (exists_extension_of_le_sublinear l L aaa bbb ccc).choose_spec.1 y
  convert this
  apply tendsto_nhds_unique h
  apply y.2.choose_spec

lemma eee : P .univ = 1 := by
  apply tmp
  simp
  exact tendsto_const_nhds

#check le_csSup

namespace Tmp 

lemma le_cbiSup {α : Type u_1} {ι : Type*} [inst : ConditionallyCompleteLattice α]
    {f : ι → α} (s : Set ι) (hf : BddAbove (f '' s)) (i : ι) (hi : i ∈ s) :
    f i ≤ ⨆ i ∈ s, f i := by
  apply le_ciSup_of_le _ i
  · rw [ciSup_pos hi]
  · obtain ⟨b, hb⟩ := hf
    use b ⊔ (sSup ∅)
    rintro j ⟨j, rfl⟩
    simp
    by_cases hj : j ∈ s
    · rw [ciSup_pos hj]
      apply le_sup_of_le_left
      apply hb ⟨j, hj, rfl⟩
    · rw [ciSup_neg hj]
      apply le_sup_right

/-
lemma cbiSup_le_iff {α : Type u_1} {ι : Type*} [inst : ConditionallyCompleteLattice α]
    [Nonempty ι] {f : ι → α} {a : α} (s : Set ι) (hs : s.Nonempty)
    (hf : BddAbove (f '' s)) : ⨆ i ∈ s, f i ≤ a ↔ ∀ i ∈ s, f i ≤ a := by
  sorry
-/

/-
lemma cbiSup_eq_ciSup_set {α : Type u_1} {ι : Type*}
    [inst : ConditionallyCompleteLattice α] {f : ι → α} (s : Set ι)
    (h : BddAbove (f '' s)) : ⨆ i ∈ s, f i = ⨆ i : s, f i := by
  apply le_antisymm 
  · sorry
  · sorry

lemma le_cbiSup {α : Type u_1} {ι : Type*} [inst : ConditionallyCompleteLattice α]
    {f : ι → α} (s : Set ι) (h : BddAbove (f '' s)) (i : ι) (hi : i ∈ s) :
    f i ≤ ⨆ i ∈ s, f i :=
  (cbiSup_eq_ciSup_set s h) ▸ (le_ciSup_set h hi)

lemma cbiSup_le_iff {α : Type u_1} {ι : Type*} [inst : ConditionallyCompleteLattice α]
    [Nonempty ι] {f : ι → α} {a : α} (s : Set ι) (hs : s.Nonempty)
    (h : BddAbove (f '' s)) : ⨆ i ∈ s, f i ≤ a ↔ ∀ i ∈ s, f i ≤ a :=
  (cbiSup_eq_ciSup_set s h) ▸ (ciSup_set_le_iff hs h) 
-/

-- P(finite subset) = 0
lemma fff (A : Set ℕ) (h : A.Finite) : P A = 0 := by
  apply tmp
  apply tendsto_atTop_of_eventually_const (i₀ := ⨆ n ∈ A, n + 1)
  intro i hi
  simp at hi
  rw [Set.indicator_eq_zero_iff_notMem]
  /- rw [cbiSup_le_iff _ _ _] at hi  -/
  rw [ciSup_le_iff] at hi
  · intro hiA
    have : Nonempty (i ∈ A) := ⟨hiA⟩
    specialize hi i
    rw [ciSup_le_iff] at hi
    · specialize hi hiA
      omega
    · simp 
  · use i
    unfold upperBounds
    simp
    intro n
    by_cases hn : n ∈ A
    · rw [ciSup_pos hn]
      refine le_trans ?_ hi
      apply le_cbiSup _ _ n hn
      exact (h.image _).bddAbove
    · simp [hn]
     
lemma eee (A B : Set ℕ) (h : Disjoint A B) : P (A ∪ B) = P A + P B := by
  simp only [P, Set.indicator_union_of_disjoint h]
  rw [← map_add]
  rfl
