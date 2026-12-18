import FiniteRangeAudit.Vocabulary.Games.Dimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.BorelCantelli

/- Copied verbatim from `FiniteRange/Shared/GameEndpoint.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Deterministic errors of both evaluations at a common scale in Games C5. -/
namespace FiniteRange.Games.Counterexample
noncomputable section
variable {Z : Type*} [AddCommGroup Z] {u : Bool → Z} {ω : BondField Z}
  {x : Z} {l n b t : ℕ}

def evaluate {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (G : Game Z I J) (rule : Rule) (n : ℕ) (x : Z) : Bool → ℝ
  | false => G.average rule n x
  | true => G.discountValue rule (1/(n:ℝ)) x

end
end FiniteRange.Games.Counterexample
