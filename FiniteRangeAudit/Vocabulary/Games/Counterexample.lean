import FiniteRangeAudit.Vocabulary.Games.Affine
import Mathlib.Tactic.DeriveFintype

/- Copied verbatim from `FiniteRange/Games/Counterexample.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## C1: the four by eight array

Each site's two downward bond indicators determine its entire payoff vector.
No independence of the entries within that vector is needed.
-/

open Filter Topology
namespace FiniteRange.Games.Counterexample

noncomputable section

inductive Row
  | hold
  | search
  | descend (dir : Bool)
  deriving DecidableEq, Inhabited, Fintype

/-- The two downward replies and the upward search direction can be chosen
independently by Min. -/
abbrev Column := Bool × Bool × Bool

def Column.reply (j : Column) (i : Bool) : Bool :=
  if i then j.2.1 else j.2.2

variable {X : Type*} [AddCommGroup X]

/-- In parity-lattice basis coordinates the jumps u(true), u(false) are
the two upward diagonal directions. A column reply of true means stay. -/
def displacement (u : Bool → X) : Row → Column → X
  | .hold, _ => 0
  | .search, j => u j.1
  | .descend i, j => if j.reply i then 0 else -u i

/-- Independent downward bond indicators enter only at the departure site. -/
def payment (openBond : X → Bool → Bool) (x : X) : Row → Column → ℝ
  | .hold, _ => 1/2
  | .search, _ => 0
  | .descend i, j => if j.reply i then (if openBond x i then 1 else 1/2) else 1

def game (u : Bool → X) (openBond : X → Bool → Bool) : Game X Row Column :=
  latticeGame (displacement u) (payment openBond)

end
end FiniteRange.Games.Counterexample
