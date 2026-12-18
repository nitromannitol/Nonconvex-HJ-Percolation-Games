import FiniteRangeAudit.Vocabulary.Games.Assembly.LatticeModel
import FiniteRangeAudit.Vocabulary.Games.Assembly.ProportionalAE
import FiniteRangeAudit.Vocabulary.Games.Criteria
import FiniteRangeAudit.Vocabulary.Games.ErgodicAverages
import FiniteRangeAudit.Vocabulary.Games.ProjectionHeight
import FiniteRangeAudit.Vocabulary.Games.RealMoveBasis
import FiniteRangeAudit.Vocabulary.Games.SegmentErgodic
import FiniteRangeAudit.Vocabulary.Games.VisitReflection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Sort
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/- Copied verbatim from `FiniteRange/Games/Assembly/LatticeOrders.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1(i) and (ii). Obtain the ordered comparison on proportional boxes
from a single player's expected visits or from the separate signs. -/
open MeasureTheory Filter Real
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def LinearVisits (rule : Rule) (C : ℝ) :=
    (∀ x y : Site d, y-x∈moveGroup q →
      (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule x y (C*dist (embed x) (embed y))) ∨
    (∀ x y : Site d, y-x∈moveGroup q →
      (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule x y (C*dist (embed x) (embed y)))

end
end FiniteRange.Games
