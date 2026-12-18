import FiniteRangeAudit.Vocabulary.Games.Bellman

/- Copied verbatim from `FiniteRange/Games/Strategy.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## S1: backward induction for actual finite play

A plan fixes a first action, a response to each possible observed opposing
first action, and a continuation plan for every possible public order and
observed pair of actions. Thus plans can use the complete observed history.
-/

namespace FiniteRange.Games

noncomputable section

/-- True denotes Max announcing first, false denotes Min announcing first. -/
inductive MaxPlan (I J : Type*) : ℕ → Type _
  | nil : MaxPlan I J 0
  | turn {n : ℕ} (first : I) (answer : J → I)
      (next : Bool → I → J → MaxPlan I J n) : MaxPlan I J (n + 1)

/-- Min's plans, with the same two public orders and full observation. -/
inductive MinPlan (I J : Type*) : ℕ → Type _
  | nil : MinPlan I J 0
  | turn {n : ℕ} (first : J) (answer : I → J)
      (next : Bool → I → J → MinPlan I J n) : MinPlan I J (n + 1)

namespace Game

variable {X I J : Type*} (G : Game X I J)

/-- Actual expected weighted payment of a pair of plans. For the fair order
both branches have probability 1/2, independently on every subsequent turn.
The kth payment (k counted from zero) has weight a * b^k. -/
def planPayoff (rule : Rule) (a b : ℝ) :
    (n : ℕ) → MaxPlan I J n → MinPlan I J n → X → ℝ
  | 0, .nil, .nil, _ => 0
  | n + 1, .turn i answerMax nextMax, .turn j answerMin nextMin, x =>
    let j' := answerMin i
    let i' := answerMax j
    let maxFirst := a * G.reward x i j' +
      b * planPayoff rule a b n (nextMax true i j') (nextMin true i j') (G.next x i j')
    let minFirst := a * G.reward x i' j +
      b * planPayoff rule a b n (nextMax false i' j) (nextMin false i' j) (G.next x i' j)
    match rule with
    | .maxFirst => maxFirst
    | .minFirst => minFirst
    | .fair => (maxFirst + minFirst) / 2

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

end Game
end
end FiniteRange.Games
