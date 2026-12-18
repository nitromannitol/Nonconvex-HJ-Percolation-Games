import FiniteRange.Games.PairComparison
import FiniteRange.Games.WordDeviation

/-! Turn the two actual paths of S4 into the finite-alphabet words of S3.
The two exceptional letters distinguish left and right inward steps. -/

namespace FiniteRange.Games

noncomputable section

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

def pairLetter : PairStep → Option Bool
  | .ordinary => none
  | .leftInward => some true
  | .rightInward => some false

def pairException (e : X) (left : Bool) (a : Bool) : X :=
  if a then (if left then e else 0) else (if left then 0 else -e)

theorem pairCounted_cons (e v : X) (left : Bool) (a : PairStep) (w : List PairStep) :
    countedWord v (pairException e left) ((a::w).map pairLetter) =
      (match a with
      | .ordinary => (true,v)
      | .leftInward => (false,if left then e else 0)
      | .rightInward => (false,if left then 0 else -e)) ::
        countedWord v (pairException e left) (w.map pairLetter) := by
  cases a <;> rfl

theorem pair_word_sum (A : X → ℝ) (e v : X) (left : Bool) (w : List PairStep) (x : X) :
    ((ordinarySites x (countedWord v (pairException e left) (w.map pairLetter))).map A).sum =
      pairWordSum A e v left w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [pairCounted_cons]
    cases a <;> cases left <;> simp only [ordinarySites,pairWordSum,if_true,if_false,
      Bool.false_eq_true,List.map_cons,List.sum_cons,add_zero,sub_eq_add_neg,ih]

theorem pair_word_ordinary_count (e v : X) (left : Bool) (w : List PairStep) (x : X) :
    (ordinarySites x (countedWord v (pairException e left) (w.map pairLetter))).length =
      ordinaryCount w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [pairCounted_cons]
    cases a <;> simp only [ordinarySites,ordinaryCount,if_true,if_false,Bool.false_eq_true,
      List.length_cons,ih]

theorem pair_word_exception_count (e v : X) (left : Bool) (w : List PairStep) (height : X →+ ℤ) :
    wordExceptions (heightWord height (countedWord v (pairException e left) (w.map pairLetter))) =
      exceptionCount w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [pairCounted_cons]
    simp only [heightWord] at ih
    cases a <;> simp only [heightWord,List.map_cons,wordExceptions,exceptionCount,
      if_true,if_false,Bool.false_eq_true,zero_add,ih,Nat.add_comm]

/-- The all-word event bounds every comparison trace, whichever trace is
chosen by Bellman optimization in the realized environment. -/
theorem pair_deviation_from_all_words (A : X → ℝ) (e v : X) (left : Bool) (x : X)
    (height : X →+ ℤ) (η P b : ℝ)
    (h : ∀ w : List (Option Bool),
      |((ordinarySites x (countedWord v (pairException e left) w)).map A).sum| ≤
        η*(ordinarySites x (countedWord v (pairException e left) w)).length+
        P*wordExceptions (heightWord height (countedWord v (pairException e left) w))+b) :
    ∀ w, |pairWordSum A e v left w x| ≤ η*ordinaryCount w+P*exceptionCount w+b := by
  intro w
  have hh := h (w.map pairLetter)
  rwa [pair_word_sum,pair_word_ordinary_count,pair_word_exception_count] at hh

end
end FiniteRange.Games
