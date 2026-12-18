import FiniteRangeAudit.Vocabulary.Games.Affine
import FiniteRangeAudit.Vocabulary.Games.RandomField
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.List.OfFn
import Mathlib.Dynamics.Ergodic.Ergodic

/- Copied verbatim from `FiniteRange/Games/SegmentErgodic.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! O2: the fixed-endpoint subadditive argument. X14 is precisely the
almost-sure, invariant-limit and mean conclusion of Kingman's theorem
for integrable subadditive sequences under a preserving shift. -/

open Filter Topology MeasureTheory

namespace FiniteRange.Games

noncomputable section

/-- X14, nonergodic form, on a probability-preserving transformation.
Only the almost-sure limit is used in the fixed-endpoint passage here. -/
def X14Subadditive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ (T : Ω → Ω), MeasurePreserving T μ μ → ∀ f : ℕ → Ω → ℝ,
    (∀ n, Integrable (f n) μ) →
    (∀ᵐ ω ∂μ, ∀ n m, f (n+m) ω ≤ f n ω+f m (T^[n] ω)) →
    (∃ B : ℝ, ∀ n, -B*n ≤ ∫ ω, f n ω ∂μ) →
    ∃ v : Ω → ℝ, Integrable v μ ∧ (∀ᵐ ω ∂μ, v (T ω)=v ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => f n ω/(n:ℝ)) atTop (𝓝 (v ω))) ∧
      (∫ ω, v ω ∂μ) = sInf {a : ℝ | ∃ n : ℕ, 0<n ∧ a=(∫ ω, f n ω ∂μ)/n}

variable {X A Ω : Type*} [AddCommGroup X] [DecidableEq X]
variable [Fintype A] [DecidableEq A] [MeasurableSpace Ω]

end
end FiniteRange.Games
