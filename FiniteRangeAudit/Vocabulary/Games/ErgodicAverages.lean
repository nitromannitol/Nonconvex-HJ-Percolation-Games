import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Invariants

/- Copied verbatim from `FiniteRange/Games/ErgodicAverages.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! X6: the permitted pointwise ergodic theorem, and elementary
applications to the conditional limiting densities of decreasing marks.
The external contract is the ordinary probability-preserving ergodic
theorem, including its nonergodic conditional-expectation conclusion. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def ergodicAverage (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range n, f (T^[j] ω))/n

def X6Pointwise (μ : Measure Ω) : Prop :=
  ∀ (T : Ω → Ω), MeasurePreserving T μ μ → ∀ f : Ω → ℝ, Integrable f μ →
    ∀ᵐ ω ∂μ, Tendsto (fun n => ergodicAverage T f n ω) atTop
      (𝓝 ((μ[f | MeasurableSpace.invariants T]) ω))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

end
end FiniteRange.Games
