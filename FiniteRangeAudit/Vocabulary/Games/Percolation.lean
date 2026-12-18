import FiniteRangeAudit.Vocabulary.Games.Counterexample

/- Copied verbatim from `FiniteRange/Games/Percolation.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## C3–C4: deterministic geometry on the parity lattice

A site has coordinates in the two upward basis directions. In the parity
representation the height is their sum and the transverse coordinate their
difference, giving exactly the lattice x+t even. Paths are parametrized
by integer height.
-/

namespace FiniteRange.Games.Counterexample

noncomputable section

abbrev PlaneSite := ℤ × ℤ

def upward : Bool → PlaneSite
  | true => (1,0)
  | false => (0,1)

def height (z : PlaneSite) : ℤ := z.1+z.2
def transverse (z : PlaneSite) : ℤ := z.1-z.2

/-- A sequence of nearest-neighbor upward steps, parametrized by height.
All geometry outside the given integer interval is immaterial. -/
structure UpPath (lo hi : ℤ) where
  pos : ℤ → PlaneSite
  height_eq : ∀ t, lo ≤ t → t ≤ hi → height (pos t) = t
  step : ∀ t, lo ≤ t → t < hi → ∃ i, pos (t+1) = pos t + upward i

def UpPath.IsOpen {lo hi : ℤ} (P : UpPath lo hi) (ω : PlaneSite → Bool → Bool) : Prop :=
  ∀ t, lo ≤ t → t < hi → ∃ i, P.pos (t+1) = P.pos t + upward i ∧ ω (P.pos (t+1)) i = true

def UpPath.InStrip {lo hi : ℤ} (P : UpPath lo hi) (left right : ℤ) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → left ≤ transverse (P.pos t) ∧ transverse (P.pos t) ≤ right

end
end FiniteRange.Games.Counterexample
