import FiniteRangeAudit.Vocabulary.HJ.Assembly.C2Reduction
import FiniteRangeAudit.Vocabulary.HJ.Assembly.Noncoercive

/-!
# Theorems 1.1 and 1.2 of the Hamilton–Jacobi paper, restated for the comparator

This file and the files it imports, under `FiniteRangeAudit/Vocabulary/`, depend only on
Mathlib. They copy, verbatim and file by file, every definition of the library `FiniteRange`
that the two statements below use, together with the few instances and notations needed to
read them. The statements are copied from `FiniteRange/HJ/Assembly/C2Reduction.lean` and
`FiniteRange/HJ/Assembly/Noncoercive.lean`, with `sorry` in place of the proofs.

The comparator (https://github.com/leanprover/comparator) checks that every definition used
in these statements is identical here and in the library, that the library proves both
statements with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and that the
Lean kernel and the independent nanoda kernel accept the proofs.

The outside results that the paper cites are hypotheses of the statements: `PerronX1`,
`StabilityX2`, `ConeComparisonX3`, `TestSmoothingX9`, `C2ReductionX10` and `MarkedPoissonX8`
(see the README).
-/

namespace FiniteRange.HJ

section
open Set MeasureTheory
variable {d : ℕ} {F : Hamiltonian d} {g : Space d → ℝ} {u : SpaceTime d → ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Ω → Hamiltonian d}

/-- **Theorem 1.1.** In dimension `d ≥ 2`, under (H1)–(H4) (`StandingHypotheses`), there are
a continuous effective Hamiltonian `U` and, for almost every environment, solutions of the
equation at every scale `ε` that converge to the solution of `u_t + U(Du) = 0`, for every
uniformly continuous initial datum (`Homogenizes`). `AffineConclusion` records that `U` is
locally Lipschitz and coercive and gives the uniform estimate for affine data. -/
theorem homogenization_c2 (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : TestSmoothingX9 d) (X10 : C2ReductionX10 d)
    (hd : 2 ≤ d) (hf : StandingHypotheses μ H) :
    ∃ (U : Space d → ℝ) (F : Ω → Evolution d), Continuous U ∧
      AffineConclusion μ F U ∧ ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (F ω) ∧
        (∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (F ω) ε)) ∧
        UniformAffineConvergence (F ω) U ∧ Homogenizes (F ω) U :=
  sorry

end

section
open MeasureTheory Filter Topology
variable {d : ℕ}

/-- **Theorem 1.2.** In every dimension `d ≥ 1` there is a random Hamiltonian with the
regularity, stationarity and finite range of Theorem 1.1 but not uniformly coercive, for
which, almost surely, the solution from zero initial data fails to converge at `(0, 1)`.
`TrapCounterexample` records the smooth `[0, 1]`-valued field and the almost sure limits
`liminf b_t(0, 0) = 0` and `limsup b_t(0, 0) = 1`. -/
theorem trap_counterexample (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X8 : MarkedPoissonX8 d) (hd : 1 ≤ d) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      @IsProbabilityMeasure Ω m μ ∧ ∃ (H : Ω → Hamiltonian d) (S : Ω → Evolution d),
        @TrapCounterexample d Ω m μ H S ∧ ¬ UniformCoercivity H ∧
          ∀ᵐ ω ∂μ, FailsAtUnitTime (S ω) :=
  sorry

end

end FiniteRange.HJ
