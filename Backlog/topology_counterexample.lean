import Mathlib

variable (X : Type*)

def CocountableTopology (X : Type*) := X

theorem Set.Countable.sInter {α : Type*} {s : Set (Set α)} :
    (∃ t ∈ s, t.Countable) → (⋂₀ s).Countable := by
  intro h
  obtain ⟨t, ht, ht'⟩ := h
  have : ⋂₀ s ⊆ t := by
    intro x hx
    exact hx t ht
  apply Set.Countable.mono this ht'

namespace CocountableTopology

def of : X ≃ CocountableTopology X := Equiv.refl X

instance : TopologicalSpace (CocountableTopology X) where
  IsOpen s := s.Nonempty → sᶜ.Countable
  isOpen_univ := by simp
  isOpen_inter s t hs ht hst := by
    rw [Set.compl_inter]
    rw [Set.inter_nonempty] at hst
    obtain ⟨x, hxs, hxt⟩ := hst
    have : s.Nonempty := ⟨x, hxs⟩
    specialize hs this
    have : t.Nonempty := ⟨x, hxt⟩
    specialize ht this
    exact Set.Countable.union hs ht
  isOpen_sUnion s h h':= by
    rw [Set.compl_sUnion]
    apply Set.Countable.sInter
    rw [Set.nonempty_sUnion] at h'
    obtain ⟨t, ht, ht'⟩ := h'
    use tᶜ
    specialize h t ht ht'
    refine ⟨?_, h⟩
    simp [Set.mem_image, ht]

theorem isOpen_iff {s : Set (CocountableTopology X)} :
    IsOpen s ↔ s.Nonempty → sᶜ.Countable := Iff.rfl

end CocountableTopology

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

open Topology CocountableTopology

def f : CocountableTopology ℝ → ℝ := (of ℝ).symm

theorem Cardinal.Real.not_Iic_countable (x : ℝ) : ¬ (Set.Iic x).Countable := by
  intro h
  have : ¬(Set.Icc (x - 1) x).Countable := by simp
  apply this
  have : Set.Icc (x - 1) x ⊆ Set.Iic x := by simp [Set.Icc_subset_Iic_iff]
  exact Set.Countable.mono this h

example : ¬ Continuous f := by
  intro h
  let s : Set ℝ := Set.Ioi 0
  have : IsOpen s := by
    unfold s
    exact isOpen_Ioi
  have := h.isOpen_preimage s this
  rw [isOpen_iff] at this
  have h' : (f ⁻¹' s).Nonempty := by
    unfold f
    rw [← Equiv.image_eq_preimage_symm, Set.image_nonempty]
    unfold s
    exact Set.nonempty_Ioi
  specialize this h'
  unfold f s at this
  simp only [← Set.preimage_compl, Set.compl_Ioi] at this
  apply Cardinal.Real.not_Iic_countable 0
  simpa using this.image (of ℝ).symm

lemma eventually_constant (x : ℕ → CocountableTopology ℝ)
    (x₀ : CocountableTopology ℝ)
    (hx : Filter.Tendsto x Filter.atTop (𝓝 x₀)) :
    ∃ N, ∀ n ≥ N, x n = x₀ := by
  let U := ((x '' Set.univ) \ {x₀})ᶜ
  rw [tendsto_atTop_nhds] at hx
  have : x₀ ∈ U := by
    unfold U
    simp 
  specialize hx U this
  have : IsOpen U := by
    rw [isOpen_iff]
    intro _
    unfold U
    simp
    have : Set.range x \ {x₀} ⊆ Set.range x := Set.diff_subset
    exact Set.Countable.mono this (Set.countable_range x)

  specialize hx this
  obtain ⟨N, hN⟩ := hx
  use N
  intro n hn
  specialize hN n hn
  unfold U at hN
  simpa using hN

example : SeqContinuous f := by
  intro x x₀ hx
  have := eventually_constant x x₀ hx 
  obtain ⟨N, hN⟩ := this
  have : ∀ n ≥ N, (f ∘ x) n = f x₀ := by
    intro n hn
    specialize hN n hn
    simp [hN]
  apply tendsto_atTop_of_eventually_const this
