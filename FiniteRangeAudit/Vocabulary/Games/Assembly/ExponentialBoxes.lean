import FiniteRangeAudit.Vocabulary.Games.Affine
import FiniteRangeAudit.Vocabulary.Games.Assembly.ProportionalAE
import FiniteRangeAudit.Vocabulary.Games.MoveLattice
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Maps.Proper.Basic

/- Copied verbatim from `FiniteRange/Games/Assembly/ExponentialBoxes.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! O3. The exponential class is stable under finite unions, and
the same single-block estimate gives exponential discount bounds. -/
open Filter MeasureTheory Real
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

variable {X I J P Ω : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def ExponentialDiscount (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (μ : Measure Ω) :=
  ∀ A≥0, ∀ ε>0, ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ᶠ t : ℝ in atTop, μ.real (discountBad G rule origin h A ε t)≤C*exp (-c*t)

end
end FiniteRange.Games
