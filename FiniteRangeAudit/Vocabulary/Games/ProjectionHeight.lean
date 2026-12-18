import FiniteRangeAudit.Vocabulary.Games.Affine
import FiniteRangeAudit.Vocabulary.Games.MoveLattice

/- Copied verbatim from `FiniteRange/Games/ProjectionHeight.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! S3: the integer projection onto the ordinary nonzero lattice jump.
It gives strictly positive integer progress and a Euclidean distance
bound, as required by the residue-class separation argument. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

def integerDot (u : Site d) : Site d →+ ℤ where
  toFun x := ∑ i, u i*x i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

end
end FiniteRange.Games
