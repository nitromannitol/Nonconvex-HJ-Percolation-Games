import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.Linarith

/-! The independent-copy estimate and simultaneous extension in HJ D0. -/

open MeasureTheory ProbabilityTheory Set Filter Topology
namespace FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exists_nonnull_sublevel (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → ℝ) :
    ∃ m : ℕ, μ (Y ⁻¹' Iic (m : ℝ)) ≠ 0 := by
  by_contra! h
  have hall : (⋃ m : ℕ, Y ⁻¹' Iic (m : ℝ)) = univ := by
    apply eq_univ_of_forall
    intro ω
    obtain ⟨m, hm⟩ := exists_nat_gt (Y ω)
    exact mem_iUnion.mpr ⟨m, hm.le⟩
  have hz := measure_iUnion_null h
  rw [hall, measure_univ] at hz
  exact one_ne_zero hz

theorem independent_bound {X Y : Ω → ℝ} (hi : IndepFun X Y μ)
    {c : ℝ} (hd : ∀ ω, X ω ≤ Y ω + c) : ∃ A : ℝ, μ (X ⁻¹' Ioi A) = 0 := by
  obtain ⟨m,hm⟩ := exists_nonnull_sublevel μ Y
  refine ⟨m+c, ?_⟩
  have h := hi.measure_inter_preimage_eq_mul (Ioi (m+c)) (Iic m)
    measurableSet_Ioi measurableSet_Iic
  have he : X ⁻¹' Ioi (m+c) ∩ Y ⁻¹' Iic m = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ω ⟨hx,hy⟩
    exact (not_lt_of_ge ((hd ω).trans (add_le_add_left (show Y ω ≤ (m : ℝ) from hy) c))) hx
  rw [he, measure_empty] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hm

variable {E : Type*} [TopologicalSpace E] [TopologicalSpace.SeparableSpace E]

theorem stationary_bound (X : E → Ω → ℝ) {x y : E} (hi : IndepFun (X x) (X y) μ)
    {c : ℝ} (hd : ∀ ω, X x ω ≤ X y ω + c)
    (hs : ∀ z a, μ (X z ⁻¹' Ioi a) = μ (X x ⁻¹' Ioi a))
    (hc : ∀ ω, Continuous (fun z => X z ω)) :
    ∃ A : ℝ, ∀ᵐ ω ∂μ, ∀ z, X z ω ≤ A := by
  obtain ⟨A,hA⟩ := independent_bound hi hd
  obtain ⟨s,hsc,hsd⟩ := TopologicalSpace.exists_countable_dense E
  have h : ∀ᵐ ω ∂μ, ∀ z ∈ s, X z ω ≤ A := by
    refine (ae_ball_iff hsc).mpr ?_
    intro z _
    rw [ae_iff]
    simp only [not_le]
    exact (hs z A).trans hA
  refine ⟨A, h.mono ?_⟩
  intro ω hω z
  exact closure_minimal (s := s) (t := {p | X p ω ≤ A}) (fun p hp => hω p hp)
    (isClosed_le (hc ω) continuous_const) (hsd z)

end FiniteRange.Shared
