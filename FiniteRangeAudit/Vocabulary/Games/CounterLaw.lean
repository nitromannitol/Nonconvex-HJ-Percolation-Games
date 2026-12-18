import FiniteRangeAudit.Vocabulary.Games.Embedding
import FiniteRangeAudit.Vocabulary.Games.RandomField
import Mathlib.Probability.Distributions.Bernoulli

/- Copied verbatim from `FiniteRange/Games/CounterLaw.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! ## C1, C6: a probability space with independent bond indicators

The product law is built in mathlib. The inner product consists of the
two bits at one site, and the outer product gives independent sites.
-/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

abbrev BondField (X : Type*) := X → Bool → Bool

def bondPairLaw (p : unitInterval) : Measure (Bool → Bool) :=
  Measure.infinitePi (fun _ : Bool => bernoulliMeasure true false p)

def bondLaw (X : Type*) (p : unitInterval) : Measure (BondField X) :=
  Measure.infinitePi (fun _ : X => bondPairLaw p)

end
end FiniteRange.Games.Counterexample
