import FiniteRangeAudit.Vocabulary.Games.Counterexample
import Mathlib.Data.Fintype.Sum

/- Copied verbatim from `FiniteRange/Games/Embedding.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## C6: padding the move table with the remaining coordinate steps

The extra row is dominated on every old column. An extra column duplicates
one fixed old column on the old rows. Both announcement orders are preserved
separately for every continuation, before taking the coin average.
-/

namespace FiniteRange.Games

noncomputable section

variable {I J K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K]

/-- Pad a payoff matrix with one row and additional columns. -/
def padMatrix (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ) :
    Option I → J ⊕ K → ℝ
  | none, j => extra j
  | some i, .inl j => pay i j
  | some i, .inr _ => pay i anchor

namespace Game

variable {X : Type*} (G : Game X I J)

/-- The old game is embedded in a larger array. On the new row, old columns
stay and new columns take prescribed extra steps; all new-row payments are
zero. -/
def pad (anchor : J) (extraNext : X → K → X) : Game X (Option I) (J ⊕ K) where
  reward x i j := match i, j with
    | none, _ => 0
    | some i, .inl j => G.reward x i j
    | some i, .inr _ => G.reward x i anchor
  next x i j := match i, j with
    | none, .inl _ => x
    | none, .inr k => extraNext x k
    | some i, .inl j => G.next x i j
    | some i, .inr _ => G.next x i anchor

end Game

namespace Counterexample

variable {X : Type*} [AddCommGroup X]

end Counterexample
end
end FiniteRange.Games
