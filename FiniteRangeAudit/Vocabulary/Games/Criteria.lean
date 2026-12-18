import FiniteRangeAudit.Vocabulary.Games.Affine

/- Copied verbatim from `FiniteRange/Games/Criteria.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## S1, S4: two independent sign directions and zero moves -/

namespace FiniteRange.Games

noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A signed choice, with true for +, false for -. -/
def signed {X : Type*} [Neg X] (w : X) (s : Bool) : X := if s then w else -w

section Separated

variable {X : Type*} [AddCommGroup X]

def separatedMoves (u v : X) (i j : Bool) : X := signed u i + signed v j

end Separated

namespace Game

variable {X : Type*} (G : Game X I J)

end Game
end
end FiniteRange.Games
