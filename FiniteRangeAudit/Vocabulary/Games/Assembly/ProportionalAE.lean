import FiniteRangeAudit.Vocabulary.Games.Assembly.DiscountTest
import FiniteRangeAudit.Vocabulary.Shared.GameRate
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/- Copied verbatim from `FiniteRange/Games/Assembly/ProportionalAE.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! H10. Countably many proportional radii and tolerances suffice on
a common full-probability event. Interpolate the selected ages, then
apply the same quantitative block test uniformly over all parameters. -/
open Filter Set Real MeasureTheory FiniteRange.Shared
open scoped ENNReal
namespace FiniteRange.Games
noncomputable section
variable {X I J P Ω : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def ExponentialHorizon (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (μ : Measure Ω) :=
  ∀ A≥0, ∀ ε>0, ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ᶠ n : ℕ in atTop, μ.real (horizonBad G rule origin h A ε n)≤C*exp (-c*n)

def HorizonConverges (G : P→Game X I J) (rule : Rule) (origin : X) (h : P→ℝ) :=
  ∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop,
    ∀ p x, dist x origin≤A*n → |(G p).average rule n x-h p|≤ε

def DiscountConverges (G : P→Game X I J) (rule : Rule) (origin : X) (h : P→ℝ) :=
  ∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop,
    ∀ p x, dist x origin≤A*t → |(G p).discountValue rule (1/t) x-h p|≤ε

end
end FiniteRange.Games
