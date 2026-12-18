import FiniteRange.Shared.Homogenization
import FiniteRange.Shared.LipschitzApproximation

/-! Proposition 2.5 and Theorem 1.1 after eliminating Lipschitz approximation. -/
open MeasureTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {H : Ω → Hamiltonian d}
theorem affine_estimate (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (hd : 2 ≤ d) (hf : StandingHypotheses μ H) :
    ∃ (G : Ω → Hamiltonian d) (S : Ω → Evolution d) (U : Space d → ℝ),
      H =ᵐ[μ] G ∧ StandingHypotheses μ G ∧ (∀ P ≥ 1, ∃ A ≥ 0, MomentumBound G P A) ∧
      CauchyFamily G S ∧ AffineConclusion μ S U ∧
      ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (S ω) ∧ UniformAffineConvergence (S ω) U ∧
        ∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (S ω) ε) :=
  affine_main X1 X2 X3 (lipschitz_approximation d) hd hf

theorem homogenization_main (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X10 : AffineReductionX10 d)
    (hd : 2 ≤ d) (hf : StandingHypotheses μ H) :
    ∃ (U : Space d → ℝ) (F : Ω → Evolution d), Continuous U ∧
      AffineConclusion μ F U ∧ ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (F ω) ∧
        (∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (F ω) ε)) ∧
        UniformAffineConvergence (F ω) U ∧ Homogenizes (F ω) U :=
  homogenization X1 X2 X3 (lipschitz_approximation d) X10 hd hf

end FiniteRange.HJ
