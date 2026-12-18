import FiniteRange.HJ.TrapConstruction
import FiniteRange.HJ.Assembly.MarkedStationary
import FiniteRange.HJ.Assembly.SmoothKernel
import FiniteRange.Shared.LipschitzApproximation

/-! C1. The marked configuration and its smooth bounded evolution
for each summable intensity and each admissible smoothing kernel. -/
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff
namespace FiniteRange.HJ
variable {d : ℕ}

theorem trap_kernel_exists (d : ℕ) : Nonempty (TrapKernel d) :=
  trapKernel_of_X9 (smooth_kernel d)

theorem poisson_example (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X8 : MarkedPoissonX8 d) (K : TrapKernel d) (intensity : ℕ → ℝ)
    (hI : ∀ m, 0 ≤ intensity m) (hs : Summable intensity) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω), letI := m
    ∃ (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ N : RawMarkedPoisson (d := d) μ intensity,
    ∃ Q : TrapPoissonLaw (d := d) μ intensity, N.points =ᵐ[μ] Q.points ∧
      ∃ S : Ω → Evolution d, let H := fun w => trapHamiltonian K (Q.points w)
      ContinuousRandomField H ∧ UniformRegularity H ∧ Stationary μ H ∧
      (∀ E F, SeparatedBy (3/4) E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ) ∧
      (∀ w, ContDiff ℝ ∞ (Function.uncurry (H w))) ∧ (∀ w p x, 0 ≤ H w p x ∧ H w p x ≤ 1) ∧
      (∃ Cp : ℝ≥0, (Cp:ℝ) = sSup (Set.range fun r => ‖deriv trapOscillator r‖) ∧
        ∀ w x, LipschitzWith Cp (fun p => H w p x)) ∧
      (∀ w p, LipschitzWith
        (⟨∫ y, ‖fderiv ℝ K.φ y‖,integral_nonneg fun _ => norm_nonneg _⟩ : ℝ≥0) (H w p)) ∧
      (∀ w, SolvesCauchy (H w) (S w)) ∧ (∀ w, AddsConstants (S w)) ∧
      (∀ w, IsEvolutionSemigroup (S w)) ∧
      (∀ w g f, UniformContinuous g → UniformContinuous f → ∀ e,
        (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |S w t g x-S w t f x| ≤ e) := by
  obtain ⟨Ω,m,μ,hμ,⟨N⟩⟩ := X8 intensity hI hs
  letI := m
  letI := hμ
  exact ⟨Ω,m,μ,hμ,N,trap_construction_of_raw X1 X2 (lipschitz_approximation d)
    K N hI hs N.stationary_counts⟩

end FiniteRange.HJ
