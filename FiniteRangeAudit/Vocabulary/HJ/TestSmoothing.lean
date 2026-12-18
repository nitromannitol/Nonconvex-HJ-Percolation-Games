import FiniteRangeAudit.Vocabulary.HJ.Perron
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/- Copied verbatim from `FiniteRange/HJ/TestSmoothing.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Set Filter InnerProductSpace ContinuousLinearMap
open scoped Topology

variable {d : ℕ}

/-- The C² test convention used by the deterministic reduction theorem. -/
def IsC2Subsolution (H : Hamiltonian d) (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) : Prop :=
  UpperSemicontinuousOn u D ∧
  ∀ z ∈ D, ∀ φ : SpaceTime d → ℝ, ContDiffAt ℝ 2 φ z →
    ∀ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMaxOn (fun y => u y-φ y) D z → r+H p z.1 ≤ 0

def IsC2Supersolution (H : Hamiltonian d) (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) : Prop :=
  LowerSemicontinuousOn u D ∧
  ∀ z ∈ D, ∀ φ : SpaceTime d → ℝ, ContDiffAt ℝ 2 φ z →
    ∀ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMinOn (fun y => u y-φ y) D z → 0 ≤ r+H p z.1

/-- X9 applied to a C¹ test on a smaller closed ball. Values and first
derivatives converge uniformly there by ordinary smoothing. -/
def TestSmoothingX9 (d : ℕ) : Prop :=
  ∀ (φ : SpaceTime d → ℝ) (z : SpaceTime d), ContDiffAt ℝ 1 φ z →
    ∀ R > (0:ℝ), ∃ r > 0, r ≤ R ∧ ∃ ψ : ℕ → SpaceTime d → ℝ,
      ∀ n y, y ∈ Metric.closedBall z r →
        ContDiffAt ℝ 2 (ψ n) y ∧ |ψ n y-φ y| ≤ 1/(n+1:ℝ) ∧
        ‖fderiv ℝ (ψ n) y-fderiv ℝ φ y‖ ≤ 1/(n+1:ℝ)

end FiniteRange.HJ
