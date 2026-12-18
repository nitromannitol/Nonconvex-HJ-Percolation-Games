import FiniteRangeAudit.Vocabulary.Games.SegmentErgodic
import Mathlib.Probability.Independence.Basic

/- Copied verbatim from `FiniteRange/Games/SelfBoundingX15.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! X15: the explicitly allowed weak self-bounding upper-tail result of
Boucheron, Lugosi and Massart, for a=0. It is applied only to the finite
independent core arrays in the one-player argument. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

universe u v

variable {Ω : Type*} [MeasurableSpace Ω]

def X15SelfBoundingFor (μ : Measure Ω) (K : Type u) (V : Type v) [Fintype K] [MeasurableSpace V] : Prop :=
  ∀ (X : K → Ω → V),
    (∀ i, Measurable (X i)) → iIndepFun X μ →
    ∀ (F : (K → V) → ℝ) (Fomit : K → (K → V) → ℝ),
      Measurable F → (∀ i, Measurable (Fomit i)) →
      (∀ z, 0≤F z) → Integrable (fun ω => F (fun i => X i ω)) μ →
      (∀ i z z', (∀ j≠i, z j=z' j) → Fomit i z=Fomit i z') →
      (∀ i z, Fomit i z≤F z) → ∀ b : ℝ, 0<b →
      (∀ z, (∑ i, (F z-Fomit i z)^2)≤b) → ∀ s : ℝ, 0<s →
      μ.real {ω | ∫ ω', F (fun i => X i ω') ∂μ+s≤F (fun i => X i ω)} ≤ Real.exp (-(s^2)/(2*b))

/-- The same external theorem quantified over the finite coordinate
index type and the common coordinate space. -/
def X15SelfBounding (μ : Measure Ω) : Prop :=
  ∀ (K : Type u) (V : Type v) [Fintype K] [MeasurableSpace V], X15SelfBoundingFor μ K V

end
end FiniteRange.Games
