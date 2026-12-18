import FiniteRangeAudit.Vocabulary.Games.Discount
import Mathlib.Algebra.Group.Hom.Basic

/- Copied verbatim from `FiniteRange/Games/Affine.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## S1, H2: affine conjugacy and lattice specialization -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

namespace Game

variable (G : Game X I J)

end Game

/-- The fixed move array model on an additive site lattice. -/
def latticeGame [Add X] (q : I → J → X) (g : X → I → J → ℝ) : Game X I J :=
  ⟨g, fun x i j => x + q i j⟩

end
end FiniteRange.Games
