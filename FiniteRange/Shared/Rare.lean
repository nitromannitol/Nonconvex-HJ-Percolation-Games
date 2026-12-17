import FiniteRange.Shared.Threshold
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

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

instance Rate.good_neBot : (R.good μ).NeBot := by
  apply neBot_iff.mpr
  intro h
  have h' : R.small (fun i => μ.real {ω | (i,ω) ∉ (∅ : Set (ι × Ω))}) := by
    change (∅ : Set (ι × Ω)) ∈ R.good μ
    rw [h]
    exact mem_bot
  exact R.proper (by simpa using h')

theorem Rate.eventually_iff {P : ι → Ω → Prop} :
    (∀ᶠ z in R.good μ, P z.1 z.2) ↔ R.small (fun i => μ.real {ω | ¬ P i ω}) := Iff.rfl

theorem Rate.of_eventually {P : ι → Ω → Prop} (h : ∀ᶠ i in F, ∀ ω, P i ω) :
    ∀ᶠ z in R.good μ, P z.1 z.2 := by
  rw [R.eventually_iff μ]
  apply R.mono _ R.zero
  exact h.mono fun i hi => by simp [hi]

theorem Rate.upper_iff {X : ι × Ω → ℝ} {a : ℝ} :
    (∀ᶠ z in R.good μ, X z ≤ a) ↔ R.small (fun i => μ.real {ω | a < X (i,ω)}) := by
  simpa using R.eventually_iff μ (P := fun i ω => X (i,ω) ≤ a)

theorem Rate.lower_iff {X : ι × Ω → ℝ} {a : ℝ} :
    (∀ᶠ z in R.good μ, a ≤ X z) ↔ R.small (fun i => μ.real {ω | X (i,ω) < a}) := by
  simpa using R.eventually_iff μ (P := fun i ω => a ≤ X (i,ω))

end
end FiniteRange.Shared
