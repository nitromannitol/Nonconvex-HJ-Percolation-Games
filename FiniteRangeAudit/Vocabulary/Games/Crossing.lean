import FiniteRangeAudit.Vocabulary.Games.Percolation

/- Copied verbatim from `FiniteRange/Games/Crossing.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## C3: rectangle crossings and their deterministic gluing -/

namespace FiniteRange.Games.Counterexample

noncomputable section

def VerticalCross (ω : PlaneSite → Bool → Bool) (left right bottom top : ℤ) : Prop :=
  ∃ P : UpPath bottom top, P.IsOpen ω ∧ P.InStrip left right

def HorizontalCross (ω : PlaneSite → Bool → Bool) (left right bottom top : ℤ)
    (rightward : Bool) : Prop :=
  ∃ s t : ℤ, bottom ≤ s ∧ s ≤ t ∧ t ≤ top ∧
    ∃ P : UpPath s t, P.IsOpen ω ∧ P.InStrip left right ∧
      (if rightward then transverse (P.pos s) = left ∧ transverse (P.pos t) = right
       else transverse (P.pos s) = right ∧ transverse (P.pos t) = left)

end
end FiniteRange.Games.Counterexample
