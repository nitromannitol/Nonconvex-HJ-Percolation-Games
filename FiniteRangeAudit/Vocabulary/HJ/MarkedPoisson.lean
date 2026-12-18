import FiniteRangeAudit.Vocabulary.HJ.RandomField
import FiniteRangeAudit.Vocabulary.HJ.TrapField
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/- Copied verbatim from `FiniteRange/HJ/MarkedPoisson.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

abbrev MarkSpace (d : ℕ) := ℕ × Space d

/-- Lebesgue intensity with a summable mass assigned to each discrete mark. -/
def markedIntensity (d : ℕ) (intensity : ℕ → ℝ) : Measure (MarkSpace d) :=
  Measure.sum fun m : ℕ =>
    ENNReal.ofReal (intensity m) • Measure.map (fun x : Space d => (m,x)) volume

abbrev MarkedCountIndex (d : ℕ) := {A : Set (MarkSpace d) // MeasurableSet A}

@[reducible] def markedPoissonSigma (N : Ω → Measure (MarkSpace d)) (E : Set (MarkSpace d)) : MeasurableSpace Ω :=
  ⨆ i : {A : MarkedCountIndex d // (A : Set (MarkSpace d)) ⊆ E},
    MeasurableSpace.comap (fun ω => N ω i.val) inferInstance

/-- The raw X8 specialization. Only the Poisson distribution of counts of
finite intensity, measurability, and independence of disjoint marked
restrictions enter. The points are the support of the counting measure.
Local boundedness and stationarity are consequences to be proved. -/
structure RawMarkedPoisson (μ : Measure Ω) (intensity : ℕ → ℝ) where
  points : Ω → TrapConfiguration d
  count : Ω → Measure (MarkSpace d)
  count_measurable : ∀ A, MeasurableSet A → Measurable (fun ω => count ω A)
  hit_count : ∀ ω A, MeasurableSet A →
    (count ω A ≠ 0 ↔ ∃ m x, x ∈ points ω m ∧ (m,x) ∈ A)
  poisson : ∀ A, MeasurableSet A → markedIntensity d intensity A < ∞ → ∀ n : ℕ,
    μ {ω | count ω A = n} = ENNReal.ofReal
      (Real.exp (-((markedIntensity d intensity).real A)) *
        ((markedIntensity d intensity).real A)^n/(n.factorial:ℝ))
  finite_count : ∀ A, MeasurableSet A → markedIntensity d intensity A < ∞ →
    ∀ᵐ ω ∂μ, count ω A < ∞
  independent : ∀ E F : Set (MarkSpace d), MeasurableSet E → MeasurableSet F →
    Disjoint E F → Indep (markedPoissonSigma count E) (markedPoissonSigma count F) μ

/-- The actual external Poisson existence input, with ordinary finite
count laws and independence, over the product marked intensity. -/
def MarkedPoissonX8 (d : ℕ) : Prop :=
  ∀ intensity : ℕ → ℝ, (∀ m, 0 ≤ intensity m) → Summable intensity →
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ μ ∧ Nonempty (@RawMarkedPoisson d Ω mΩ μ intensity)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {intensity : ℕ → ℝ}

end FiniteRange.HJ
