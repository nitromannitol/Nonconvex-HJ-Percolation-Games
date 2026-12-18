import FiniteRange.Games.ErgodicMarks
import FiniteRange.Games.OnePlayerStationary

/-! O2: convert the two Birkhoff sums on a generator and its inverse
into an actual centered integer marked-site count. -/

open MeasureTheory Filter
open scoped Classical

namespace FiniteRange.Games

noncomputable section

theorem markedIndices_card_le_sums (mark : ℤ → Prop) (R : ℕ) :
    ((markedIndices mark R).card:ℝ)≤
      (∑ j∈Finset.range (R+1), if mark (j:ℤ) then (1:ℝ) else 0)+
      (∑ j∈Finset.range (R+1), if mark (-(j:ℤ)) then (1:ℝ) else 0) := by
  classical
  let P := (Finset.range (R+1)).filter (fun j : ℕ => mark (j:ℤ))
  let N := (Finset.range (R+1)).filter (fun j : ℕ => mark (-(j:ℤ)))
  have hsub : markedIndices mark R⊆(P.image fun j : ℕ => (j:ℤ))∪(N.image fun j : ℕ => -(j:ℤ)) := by
    intro j hj
    obtain ⟨hJ,hm⟩ := Finset.mem_filter.mp hj
    obtain ⟨hJ₁,hJ₂⟩ := Finset.mem_Icc.mp hJ
    by_cases h0 : 0≤j
    · have he : (j.toNat:ℤ)=j := Int.toNat_of_nonneg h0
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j.toNat,?_,he⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [he] using hm⟩
    · have he : ((-j).toNat:ℤ)= -j := Int.toNat_of_nonneg (by omega)
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(-j).toNat,?_,by rw [he,neg_neg]⟩))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simpa [he] using hm⟩
  have hc : (markedIndices mark R).card≤P.card+N.card :=
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hcR : ((markedIndices mark R).card:ℝ)≤(P.card:ℝ)+N.card := by exact_mod_cast hc
  rw [← Finset.sum_filter,← Finset.sum_filter]
  simpa [P,N] using hcR

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Fintype A] [Nonempty A]

theorem shiftField_zsmul_iterate_inv (z : X) (j : ℕ) (g : X → A → ℝ) :
    ((shiftFieldEquiv z).symm)^[j] g=shiftField (-(j:ℤ) • z) g := by
  change (shiftField (-z))^[j] g=_
  rw [shiftField_iterate,← natCast_zsmul,smul_neg,neg_zsmul]

theorem centered_marks_sparse (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (z : X) (hstat : MeasurePreserving (shiftField z) μ μ) (hX6 : X6Pointwise μ)
    (mark : ℕ → (X → A → ℝ) → Prop) (hm : ∀ N, MeasurableSet {g | mark N g})
    (hanti : ∀ N K, N≤K → ∀ g, mark K g → mark N g)
    (hlim : ∀ᵐ g ∂μ, ∀ᶠ N : ℕ in atTop, ¬mark N g) :
    ∀ᵐ g ∂μ, ∀ ε>0, ∃ N : ℕ, ∀ᶠ R : ℕ in atTop,
      ((markedIndices (fun j => mark N (shiftField (j • z) g)) R).card:ℝ)≤ε*(R+1) := by
  have h := eventually_small_two_sided_marks (shiftFieldEquiv z) hstat hX6 mark hm hanti hlim
  filter_upwards [h] with g hg ε hε
  obtain ⟨N,hN⟩ := hg ε hε
  refine ⟨N,?_⟩
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hN
  filter_upwards [eventually_ge_atTop N₀] with R hR₀
  have hR := hN₀ (R+1) (by omega)
  have hh := markedIndices_card_le_sums (fun j => mark N (shiftField (j • z) g)) R
  have he₁ (j : ℕ) : ((shiftFieldEquiv z):((X→A→ℝ)→(X→A→ℝ)))^[j] g=
      shiftField ((j:ℤ) • z) g := by
    change (shiftField z)^[j] g=_
    rw [shiftField_iterate,natCast_zsmul]
  simp_rw [he₁,shiftField_zsmul_iterate_inv,markIndicator] at hR
  exact hh.trans (by simpa only [Nat.cast_succ] using hR)

end
end FiniteRange.Games
