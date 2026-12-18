import FiniteRangeAudit.Vocabulary.Games.RankOneCoordinates

/- Copied verbatim from `FiniteRange/Games/Assembly/LineCoordinateTransfer.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1 rank one. The actual generator coordinates of a move-group
translate, including the exact change of coefficient and both genuine
normalized evaluations. -/
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*}

def lineField (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (g : Ω→PayoffField (Site d) I J) : Ω→PayoffField ℤ I J :=
  fun ω x => g ω (origin+(e x).val)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

end
end FiniteRange.Games
