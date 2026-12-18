import FiniteRange.Shared.Rare

/-! Express a predicate on the whole index and environment pair as
a probability bound, including uncurried predicates. -/
open Filter MeasureTheory
namespace FiniteRange.Shared
theorem Rate.eventually_pair {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι}
    (r : Rate F) (μ : Measure Ω) [IsProbabilityMeasure μ] {P : ι × Ω → Prop} :
    (∀ᶠ z in r.good μ, P z) ↔ r.small (fun i => μ.real {ω | ¬P (i,ω)}) := Iff.rfl
end FiniteRange.Shared
