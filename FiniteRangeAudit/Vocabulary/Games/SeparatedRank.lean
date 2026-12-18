import FiniteRangeAudit.Vocabulary.Games.Criteria
import FiniteRangeAudit.Vocabulary.Games.MoveLattice
import Mathlib.LinearAlgebra.Dimension.Basic

/- Copied verbatim from `FiniteRange/Games/SeparatedRank.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1(ii), G3 and G4: independent displacement axes give nonzero
separate-sign jumps and rank at least two for the actual move span. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

def separatedAxes (u v : Site d) (k : Fin 2) : Space d := if k=0 then embed u else embed v

end
end FiniteRange.Games
