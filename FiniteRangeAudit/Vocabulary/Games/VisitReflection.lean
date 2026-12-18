import FiniteRangeAudit.Vocabulary.Games.Affine
import FiniteRangeAudit.Vocabulary.Games.Policy
import Mathlib.Analysis.PSeries

/- Copied verbatim from `FiniteRange/Games/VisitReflection.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! S1/S2: exchanging the roles in a visiting game exchanges the public
announcement order, while the visit payment remains one per unabsorbed
turn. Reflecting observed histories transports a single strategy and
all opposing policies. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

namespace Game

variable (G : Game X I J) [DecidableEq X]

def ForcesMaxVisit (rule : Rule) (x target : X) (C : ℝ) : Prop :=
  ∃ policy : MaxPolicy I J, ∀ opponent : MinPolicy I J, ∀ n,
    (G.visitGame target).planPayoff rule 1 1 n
      (policy.truncate n) (opponent.truncate n) x ≤ C

end Game

end
end FiniteRange.Games
