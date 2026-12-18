import FiniteRangeAudit.Vocabulary.Games.Assembly.DiscountTest
import FiniteRangeAudit.Vocabulary.Games.MoveGroupBridge
import FiniteRangeAudit.Vocabulary.Shared.GameRate
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening

/- Copied verbatim from `FiniteRange/Games/Assembly/LatticeModel.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1. Interpret the general estimates on a genuine move-lattice
translate with the Euclidean distance and the real move span. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (q : I → J → Site d)

namespace LatticeDistance
scoped instance (priority := 2000) : MetricSpace ↥(moveGroup q) := moveGroupMetric q
scoped instance (priority := 2000) : PseudoMetricSpace ↥(moveGroup q) :=
  (moveGroupMetric q).toPseudoMetricSpace
scoped instance (priority := 2000) : Dist ↥(moveGroup q) := moveGroupDist q
end LatticeDistance
open scoped LatticeDistance

variable {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule) (origin : Site d)

end
end FiniteRange.Games
