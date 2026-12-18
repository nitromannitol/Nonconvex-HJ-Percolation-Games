import FiniteRangeAudit.Vocabulary.HJ.Perron
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation

/- Copied verbatim from `FiniteRange/HJ/CauchyEvolution.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- X2 in the fixed-Hamiltonian positive-time case of D2. -/
def StabilityX2 (d : ℕ) : Prop :=
  ∀ (H : Hamiltonian d), Continuous (Function.uncurry H) →
    ∀ (u : ℕ → SpaceTime d → ℝ) (v : SpaceTime d → ℝ),
      (∀ n, IsViscositySolution H (positiveTime d) (u n)) →
      TendstoLocallyUniformlyOn u v atTop (positiveTime d) →
      IsViscositySolution H (positiveTime d) v

end FiniteRange.HJ
