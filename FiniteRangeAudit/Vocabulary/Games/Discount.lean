import FiniteRangeAudit.Vocabulary.Games.Strategy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/- Copied verbatim from `FiniteRange/Games/Discount.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## S1: infinite normalized discount, uniform truncation and comparison -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- Normalized value of the infinite discounted game, defined as the limit
of its actual finite truncations. The existence proof uses bounded rewards
and a positive rate at most one. -/
def discountValue (rule : Rule) (rate : ℝ) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ => G.discountTrunc rule rate n x)

end Game
end
end FiniteRange.Games
