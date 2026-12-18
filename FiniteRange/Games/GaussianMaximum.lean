import FiniteRange.Games.RandomField
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! O1/O2: expectation of the maximum of finitely many bounded centered
observations, using the actual tail bound at one positive threshold.
No independence across the observations is required. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] [Nonempty K]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_maximum_expectation (Y : K → Ω → ℝ) (hm : ∀ k, Measurable (Y k))
    {L t δ : ℝ} (hL : 0≤L) (ht : 0≤t) (hδ : 0≤δ)
    (hb : ∀ᵐ ω ∂μ, ∀ k, |Y k ω|≤L)
    (htail : ∀ k, μ.real {ω | t< |Y k ω|}≤δ) :
    (∫ ω, finiteMax (fun k => |Y k ω|) ∂μ) ≤ t+L*(Fintype.card K)*δ := by
  let Z := fun ω => finiteMax (fun k => |Y k ω|)
  let E := {ω | t<Z ω}
  have hZm : Measurable Z := measurable_finiteMax (fun k => continuous_abs.measurable.comp (hm k))
  have hEm : MeasurableSet E := measurableSet_lt measurable_const hZm
  have hb' : ∀ᵐ ω ∂μ, Z ω∈Set.Icc 0 L := hb.mono fun ω h =>
    ⟨(abs_nonneg (Y (Classical.choice (inferInstance : Nonempty K)) ω)).trans
      (le_finiteMax (fun k : K => |Y k ω|) (Classical.choice inferInstance)),finiteMax_le _ _ h⟩
  have hi : Integrable Z μ := Integrable.of_mem_Icc _ _ hZm.aemeasurable hb'
  have he : E⊆⋃ k : K, {ω | t< |Y k ω|} := by
    intro ω hω
    exact Set.mem_iUnion.mpr ⟨argmax (fun k => |Y k ω|),hω⟩
  have hE : μ.real E≤(Fintype.card K)*δ := by
    calc
      _ ≤ μ.real (⋃ k : K, {ω | t< |Y k ω|}) := measureReal_mono he (measure_ne_top _ _)
      _ ≤ ∑ k : K, μ.real {ω | t< |Y k ω|} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ k : K, δ := Finset.sum_le_sum (fun k _ => htail k)
      _ = _ := by simp
  have hcomp : ∀ᵐ ω ∂μ, Z ω≤t+E.indicator (fun _ => L) ω := by
    filter_upwards [hb'] with ω hω
    by_cases h : ω∈E
    · rw [Set.indicator_of_mem h]; linarith [hω.2]
    · rw [Set.indicator_of_notMem h,add_zero]
      exact le_of_not_gt h
  have hI : Integrable (E.indicator (fun _ => L)) μ := (integrable_const L).indicator hEm
  calc
    _ ≤ ∫ ω, t+E.indicator (fun _ => L) ω ∂μ := integral_mono_ae hi ((integrable_const t).add hI) hcomp
    _ = t+L*μ.real E := by
      rw [integral_add (integrable_const t) hI,integral_indicator hEm,setIntegral_const]
      simp [smul_eq_mul,mul_comm]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hE hL]

end
end FiniteRange.Games
