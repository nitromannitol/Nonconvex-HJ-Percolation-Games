import FiniteRangeAudit.Vocabulary.Shared.Threshold
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/- Copied verbatim from `FiniteRange/Shared/Rare.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! A filter on time and outcome, whose eventual inequalities encode strict tail bounds.
All exceptional probabilities are outer measures, so taking subsets needs no new
measurability assumption. -/

open MeasureTheory Filter Set
namespace FiniteRange.Shared
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}

/-- A class of small nonnegative errors, closed downwards for eventual bounds.
We allow negative inputs since only upper bounds are used. -/
structure Rate (F : Filter ι) where
  small : (ι → ℝ) → Prop
  zero : small (fun _ => 0)
  mono : ∀ {f g}, (∀ᶠ t in F, f t ≤ g t) → small g → small f
  add : ∀ {f g}, small f → small g → small (fun t => f t + g t)
  proper : ¬ small (fun _ => 1)

variable (R : Rate F) (μ : Measure Ω) [IsProbabilityMeasure μ]

def Rate.good : Filter (ι × Ω) where
  sets := {s | R.small (fun t => μ.real {ω | (t,ω) ∉ s})}
  univ_sets := by simpa using R.zero
  sets_of_superset := by
    intro s t hs hst
    exact R.mono (Eventually.of_forall fun _ => measureReal_mono
      (fun _ hn h => hn (hst h))) hs
  inter_sets := by
    intro s t hs ht
    refine R.mono (Eventually.of_forall fun i => ?_) (R.add hs ht)
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro ω h
    exact not_and_or.mp h

end
end FiniteRange.Shared
