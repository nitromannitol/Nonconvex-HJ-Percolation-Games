import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! The contact splitting probability estimate (HJ G2 and Games H5).
Independence is needed only for pairs in the deterministic separated subfamily. -/
open MeasureTheory ProbabilityTheory Set
namespace FiniteRange.Shared
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cover_probability {A : Set Ω} {E : ι → Set Ω} (s : Finset ι)
    {p : ℝ} (h : ∀ ω ∈ A, ∃ i ∈ s, ω ∈ E i) (he : ∀ i ∈ s, μ.real (E i) ≤ p) :
    μ.real A ≤ s.card * p := by
  calc
    _ ≤ μ.real (⋃ i ∈ s, E i) :=
      measureReal_mono (by
        intro ω hω
        obtain ⟨i,hi,hE⟩ := h ω hω
        exact mem_iUnion₂.mpr ⟨i,hi,hE⟩) (measure_ne_top μ _)
    _ ≤ _ := measureReal_biUnion_finset_le s E
    _ ≤ ∑ _i ∈ s, p := Finset.sum_le_sum he
    _ = _ := by simp

theorem split_probability {A : Set Ω} {C W : ι → Set Ω} (s : Finset ι)
    (far : ι → ι → Prop) {p w : ℝ}
    (hc : ∀ i ∈ s, μ.real (C i) ≤ p) (hw : ∀ i ∈ s, μ.real (W i) ≤ w)
    (hi : ∀ i ∈ s, ∀ j ∈ s, far i j → IndepSet (C i) (C j) μ)
    (hs : ∀ ω ∈ A, (∃ i ∈ s, ω ∈ W i) ∨
      ∃ i ∈ s, ∃ j ∈ s, far i j ∧ ω ∈ C i ∧ ω ∈ C j) :
    μ.real A ≤ (s.card : ℝ)^2 * (p^2 + w) := by
  classical
  let E := fun ij : ι × ι =>
    (if far ij.1 ij.2 then C ij.1 ∩ C ij.2 else ∅) ∪ W ij.1
  rw [sq (s.card : ℝ), ← Nat.cast_mul, ← Finset.card_product]
  refine cover_probability (E := E) (s ×ˢ s) ?_ ?_
  · intro ω hω
    rcases hs ω hω with ⟨i,hi,hwi⟩ | ⟨i,hsi,j,hsj,hfar,hci,hcj⟩
    · exact ⟨(i,i),Finset.mem_product.mpr ⟨hi,hi⟩,Or.inr hwi⟩
    · exact ⟨(i,j),Finset.mem_product.mpr ⟨hsi,hsj⟩,Or.inl (by
        simp only [if_pos hfar]
        exact ⟨hci,hcj⟩)⟩
  · rintro ⟨i,j⟩ hij
    obtain ⟨hsi,hsj⟩ := Finset.mem_product.mp hij
    refine (measureReal_union_le _ _).trans (add_le_add ?_ (hw i hsi))
    dsimp only
    split
    · rename_i hf
      have he := (hi i hsi j hsj hf).measure_inter_eq_mul
      rw [measureReal_def,he,ENNReal.toReal_mul,sq]
      exact mul_le_mul (hc i hsi) (hc j hsj) measureReal_nonneg
        (measureReal_nonneg.trans (hc i hsi))
    · simpa using sq_nonneg p

variable {E : Type*} [PseudoMetricSpace E] {x y a b : E} {R : ℝ}

theorem separated_centers (hx : dist x a ≤ R) (hy : dist y b ≤ R)
    (h : 9*R < dist x y) : 7*R < dist a b := by
  linarith [dist_triangle x a y, dist_triangle a b y, dist_comm y b]

theorem separated_supports (hx : dist x a ≤ 2*R) (hy : dist y b ≤ 2*R)
    (h : 7*R < dist a b) : 3*R < dist x y := by
  linarith [dist_triangle a x b, dist_triangle x y b, dist_comm x a]

end FiniteRange.Shared
