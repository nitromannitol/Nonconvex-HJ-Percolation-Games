import FiniteRangeAudit.Vocabulary.Games.Steering

/- Copied verbatim from `FiniteRange/Games/Policy.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! S1–S2: infinite observed-history policies and the actual visiting-time
hypothesis. Every finite plan is the truncation of an infinite policy.
-/

namespace FiniteRange.Games

noncomputable section

abbrev ObservedTurn (I J : Type*) := Bool × I × J
abbrev History (I J : Type*) := List (ObservedTurn I J)

/-- A policy can choose actions using the whole observed history.
The Boolean in each past turn records the publicly observed order. -/
structure MaxPolicy (I J : Type*) where
  first : History I J → I
  answer : History I J → J → I

structure MinPolicy (I J : Type*) where
  first : History I J → J
  answer : History I J → I → J

namespace MaxPolicy

variable {I J : Type*}

def after (policy : MaxPolicy I J) (turn : ObservedTurn I J) : MaxPolicy I J :=
  ⟨fun h => policy.first (turn::h), fun h j => policy.answer (turn::h) j⟩

def truncate : MaxPolicy I J → (n : ℕ) → MaxPlan I J n
  | _, 0 => .nil
  | policy, n+1 => .turn (policy.first []) (policy.answer [])
      (fun r i j => truncate (policy.after (r,i,j)) n)

variable [Nonempty I]

end MaxPolicy

namespace MinPolicy

variable {I J : Type*}

def after (policy : MinPolicy I J) (turn : ObservedTurn I J) : MinPolicy I J :=
  ⟨fun h => policy.first (turn::h), fun h i => policy.answer (turn::h) i⟩

def truncate : MinPolicy I J → (n : ℕ) → MinPlan I J n
  | _, 0 => .nil
  | policy, n+1 => .turn (policy.first []) (policy.answer [])
      (fun r i j => truncate (policy.after (r,i,j)) n)

variable [Nonempty J]

end MinPolicy

namespace Game

variable {X I J : Type*} [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- A single Min policy forces an exact visit in expected time at most C
against every opposing policy. The comparison uses all integer truncations
of the hitting time, whose expectations increase to the actual expectation.
In the absorbing game each actual payment until the target is one.
For the fair rule the expectation includes the observed order coins. -/
def ForcesMinVisit (rule : Rule) (x target : X) (C : ℝ) : Prop :=
  ∃ policy : MinPolicy I J, ∀ opponent : MaxPolicy I J, ∀ n,
    (G.visitGame target).planPayoff rule 1 1 n
      (opponent.truncate n) (policy.truncate n) x ≤ C

end Game
end
end FiniteRange.Games
