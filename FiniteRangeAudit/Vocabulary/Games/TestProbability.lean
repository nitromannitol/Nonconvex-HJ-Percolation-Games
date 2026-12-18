import FiniteRangeAudit.Vocabulary.Games.CrossingLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real

/- Copied verbatim from `FiniteRange/Games/TestProbability.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! C3/C4: derive the two positive probability estimates from the specified
critical rectangle bounds, using the internal gluing and association proofs.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace FiniteRange.Games.Counterexample

noncomputable section

/-- The exact forms of the external critical rectangle estimates used in
this project. The only uses of these records are probability inputs for
the concrete Bernoulli crossing events above. -/
structure X10CriticalRectangles (p : unitInterval) (w : ℕ → ℕ) : Prop where
  width_tendsto : Filter.Tendsto w Filter.atTop Filter.atTop
  lower : ∃ c > 0, ∀ᶠ m in Filter.atTop,
    c ≤ horizontalProb p 0 (3*(w m:ℤ)) 0 (m:ℤ) true ∧
    c ≤ verticalProb p 0 (w m:ℤ) 0 (3*(m:ℤ)) ∧
    verticalProb p 0 (3*(w m:ℤ)) 0 (m:ℤ) ≤ 1-c

/-- X12 is used only for fixed integer aspect factors L+2. -/
def X12CrossingUpper (p : unitInterval) (w : ℕ → ℕ) : Prop :=
  ∀ A : ℕ, 1 < A → ∃ c > 0, ∀ᶠ m in Filter.atTop,
    horizontalProb p 0 (w m:ℤ) 0 ((A:ℤ)*m) true ≤ 1-c

end
end FiniteRange.Games.Counterexample
