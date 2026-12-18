import FiniteRangeAudit.Vocabulary.Games.Discount

/- Copied verbatim from `FiniteRange/Games/Steering.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## S2: comparison using exact visits

The auxiliary game pays one at each turn before the first visit to the
target, and zero thereafter. Min minimizes its total and Max maximizes
it. Thus its finite value is the optimal worst-case truncated expected
hitting time, with the same observed order and the same public coins.
-/

open Filter Topology
namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def visitGame (target : X) : Game X I J where
  reward x _ _ := if x = target then 0 else 1
  next x i j := if x = target then target else G.next x i j

end Game
end
end FiniteRange.Games
