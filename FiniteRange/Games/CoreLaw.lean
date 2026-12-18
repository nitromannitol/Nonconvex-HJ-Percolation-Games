import FiniteRange.Games.CoreArrays
import FiniteRange.Games.SeparatedRegions

/-! O2: independent core readouts are derived from actual separation of
their site sets. No site-vector coordinates within a core are assumed
independent. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω X A K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [AddCommGroup X] [DecidableEq X] [Fintype A] [Nonempty A] [Fintype K] [Nonempty K] [DecidableEq K]

theorem coreArray_independent (g : Ω → X → A → ℝ) (distFn : X → X → ℝ) {ρ r : ℝ}
    (hr : ρ<r)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma (fun ω x i (_ : Unit) => g ω x i) S)
        (restrictionSigma (fun ω x i (_ : Unit) => g ω x i) T) μ)
    (cores : K → Finset X) (hsep : ∀ i j, i≠j → ∀ x∈cores i, ∀ y∈cores j, r≤distFn x y) :
    iIndepFun (fun i => coreArray (cores i) g) μ := by
  apply (iIndepFun_iff_iIndep _ _ _).mpr
  have hi := separated_regions_independent (fun ω x i (_ : Unit) => g ω x i) distFn hr hdep
    (fun i => (cores i:Set X)) hsep
  apply iIndep_of_iIndep_of_le hi
  intro i
  exact (coreArray_measurable_restriction g (cores i)).comap_le

theorem coreArray_measurable (g : Ω → X → A → ℝ) (hg : Measurable g) (S : Finset X) :
    Measurable (coreArray S g) := by
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_pi_iff.mpr
  intro a
  by_cases h : x∈S
  · simpa [coreArray,h,Function.comp_def] using ((measurable_pi_apply a).comp ((measurable_pi_apply x).comp hg))
  · simp [coreArray,h]

end
end FiniteRange.Games
