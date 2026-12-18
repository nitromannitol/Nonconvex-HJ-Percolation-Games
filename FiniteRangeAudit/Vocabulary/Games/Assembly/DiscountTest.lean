import FiniteRangeAudit.Vocabulary.Games.Discount
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.MeasureTheory.Measure.Real

/- Copied verbatim from `FiniteRange/Games/Assembly/DiscountTest.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! H10. A single deterministic horizon test controls discounted
values on a proportional ball, uniformly over a family of tilts.
The probability event uses reciprocal discount t. -/
open Filter Set MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {X I J P Ω : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def horizonBad (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (A ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ p x, dist x origin≤A*n ∧ ε < |(G ω p).average rule n x-h p|}

def discountBad (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (A ε t : ℝ) : Set Ω :=
  {ω | ∃ p x, dist x origin≤A*t ∧ ε < |(G ω p).discountValue rule (1/t) x-h p|}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

end
end FiniteRange.Games
