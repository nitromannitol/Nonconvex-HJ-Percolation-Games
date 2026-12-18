import FiniteRange.HJ.TrapStationary
import FiniteRange.HJ.PoissonGoodVersion
import FiniteRange.HJ.TrapApplication
import FiniteRange.HJ.SmoothingKernel

/-! C1. The largest-type Hamiltonian for arbitrary summable marked
intensities. Configuration normalization and field laws precede the
well-posedness and the special scales of the counterexample. -/
noncomputable section
namespace FiniteRange.HJ

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff NNReal

variable {d : ℕ} {Ω : Type*}

theorem trap_uniformRegularity (K : TrapKernel d) {ξ : Ω → TrapConfiguration d}
    (hξ : ∀ w, LocallyBoundedTypes (ξ w)) :
    UniformRegularity (fun w => trapHamiltonian K (ξ w)) := by
  obtain ⟨C,hC⟩ := trapOscillator_lipschitz
  let A := ∫ y, ‖fderiv ℝ K.φ y‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  intro P hP
  refine ⟨C,C.property,linearModulus A hA,?_,?_⟩
  · intro w x p q hp hq
    have hh := (trapHamiltonian_momentum_lipschitz K (hξ w) hC x).dist_le_mul p q
    rw [Real.dist_eq,dist_eq_norm] at hh
    exact hh
  · intro w x y p hp
    have h := (trapHamiltonian_spatial_lipschitz K (hξ w) p).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at h
    exact h

theorem trapKernel_of_X9 (X9 : KernelX9 d) : Nonempty (TrapKernel d) := by
  obtain ⟨K⟩ := X9 (1/8) (by norm_num)
  exact ⟨⟨K.φ,K.smooth,K.nonnegative,K.compact,K.outside,K.mass⟩⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- C1 for an arbitrary marked count input, after deriving its stationary
count law. The field is the convolution of the same count configuration
outside a null set. The Lipschitz constants are the exact derivative
supremum and integrated kernel derivative. -/
theorem trap_construction_of_raw (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X9 : ApproximationX9 d) (K : TrapKernel d) {intensity : ℕ → ℝ}
    (N : RawMarkedPoisson (d := d) μ intensity)
    (hI : ∀ m, 0 ≤ intensity m) (hs : Summable intensity)
    (hstat : ∀ a : Space d,
      Measure.map (fun w (A : MarkedCountIndex d) => N.count w (markedTranslate a A)) μ =
      Measure.map (fun w (A : MarkedCountIndex d) => N.count w A) μ) :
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
  obtain ⟨Q,hQ⟩ := N.goodVersion hI hs hstat
  choose S hsol hadd hsemi hcon using fun w => trap_evolution X1 X2 X9 K (Q.locallyBounded w)
  obtain ⟨Cp,hCp,hLip⟩ := trapOscillator_lipschitz_exact
  exact ⟨Q,hQ,S,trap_continuousRandomField Q K,trap_uniformRegularity K Q.locallyBounded,
    trap_field_stationary Q K,trap_range_bound Q K,
    fun w => trapHamiltonian_contDiff K (Q.locallyBounded w),
    fun w => trapHamiltonian_range K (Q.locallyBounded w),
    ⟨Cp,hCp,fun w x => trapHamiltonian_momentum_lipschitz K (Q.locallyBounded w) hLip x⟩,
    fun w p => trapHamiltonian_spatial_lipschitz K (Q.locallyBounded w) p,
    hsol,hadd,hsemi,hcon⟩

end FiniteRange.HJ
