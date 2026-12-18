import FiniteRangeAudit.Vocabulary.HJ.TrapCounterexample
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/- Copied verbatim from `FiniteRange/HJ/Assembly/Noncoercive.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Theorem 1.2. An example on a probability space in every positive dimension,
with simultaneous even and odd limits for arbitrary uniformly continuous data. -/
open MeasureTheory Filter Topology
namespace FiniteRange.HJ
variable {d : ℕ}

def FailsAtUnitTime (S : Evolution d) : Prop :=
  ¬ ∃ a : ℝ, Tendsto (fun ε => rescaledEvolution S ε 1 0 0) (𝓝[>] 0) (𝓝 a)

end FiniteRange.HJ
