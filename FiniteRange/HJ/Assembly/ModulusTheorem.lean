import FiniteRange.HJ.Assembly.SmoothKernel
import FiniteRange.HJ.Assembly.ModulusHomogenization

/-! G10 with the kernel supplied by mathlib. Only the C²-test
conversion needs the local smoothing of first derivatives. -/
open MeasureTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → Hamiltonian d}

theorem modulus_theorem (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : TestSmoothingX9 d) (X10 : C2ReductionX10 d)
    (hd : 2 ≤ d) (h : ModulusHypotheses μ H) :
    ∃ S U, ModulusConclusion μ S U ∧ ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (S ω) ∧
      (∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (S ω) ε)) ∧
      UniformAffineConvergence (S ω) U ∧ Homogenizes (S ω) U :=
  modulus_homogenization X1 X2 X3 (smooth_kernel d) X9 X10 hd h

end FiniteRange.HJ
