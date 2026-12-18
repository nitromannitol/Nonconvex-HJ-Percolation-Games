import FiniteRangeAudit.Vocabulary.Shared.CommonSubsequences
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/- Copied verbatim from `FiniteRange/Shared/GameOscillation.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Games G2. From the two common subsequences obtain exact endpoint
limits on the full horizon and discount filters. A limit in probability
would produce a deterministic subsequence converging almost surely. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games.Counterexample

variable {Z I J Ω : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    [MeasurableSpace Ω] {μ : Measure Ω} {G : Ω → Game Z I J}

def Oscillates (g : Game Z I J) :=
  ∀ x rule,
    (liminf (fun n => g.average rule n x) atTop = 1/2 ∧
     limsup (fun n => g.average rule n x) atTop = 1) ∧
    (liminf (fun r => g.discountValue rule r x) (𝓝[>] 0) = 1/2 ∧
     limsup (fun r => g.discountValue rule r x) (𝓝[>] 0) = 1)

def BothEndpoints (μ : Measure Ω) (G : Ω → Game Z I J) :=
  ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop →
    ∀ᵐ ω ∂μ, CommonLimit (G ω) ν 1 ∧ CommonLimit (G ω) ν (1/2)

end FiniteRange.Games.Counterexample
