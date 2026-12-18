import FiniteRangeAudit.Vocabulary.Games.CounterLaw
import FiniteRangeAudit.Vocabulary.Games.Percolation
import Mathlib.Data.Fintype.Pi

/- Copied verbatim from `FiniteRange/Games/Dimension.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## C6: the fixed move arrays in every integer dimension d≥2 -/

namespace FiniteRange.Games.Counterexample

noncomputable section

def coordinateStep {d : ℕ} (i : Fin d) : Site d :=
  fun j => if j=i then 1 else 0

def firstCoordinate (n : ℕ) : Fin (n+2) := ⟨0, by omega⟩
def secondCoordinate (n : ℕ) : Fin (n+2) := ⟨1, by omega⟩

def planeJump (n : ℕ) (i : Bool) : Site (n+2) :=
  if i then coordinateStep (firstCoordinate n) else coordinateStep (secondCoordinate n)

def extraCoordinate {n : ℕ} (i : Fin n) : Fin (n+2) := ⟨i.val+2, by omega⟩

abbrev ExtraAction (n : ℕ) := Fin n × Bool

def extraJump {n : ℕ} (action : ExtraAction n) : Site (n+2) :=
  if action.2 then coordinateStep (extraCoordinate action.1) else -coordinateStep (extraCoordinate action.1)

/-- The original game on the plane, in its two integer basis coordinates.
This has four Max actions and eight Min actions. -/
def planarGame (ω : BondField (Site 2)) : Game (Site 2) Row Column :=
  game (planeJump 0) ω

/-- The extended game on the first two coordinates and the remaining n
coordinate directions. The extra row and columns preserve the values at
every sample and start, while supplying all additional signed steps. -/
def extendedGame (n : ℕ) (ω : BondField (Site (n+2))) :
    Game (Site (n+2)) (Option Row) (Column ⊕ ExtraAction n) :=
  (game (planeJump n) ω).pad (false,false,false) (fun x a => x+extraJump a)

end
end FiniteRange.Games.Counterexample
