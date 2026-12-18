import FiniteRange.Shared.PoissonCounts
import FiniteRange.Shared.PoissonMarginal

/-! Derive invariance of all joint count laws under an intensity-preserving map. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FiniteRange.Shared
variable {X : Type} {Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → Measure X}

theorem poisson_invariance {ν : Measure X} [SigmaFinite ν]
    (hN : ∀ B, MeasurableSet B → Measurable (fun ω => N ω B)) (hn : DisjointCounts μ N)
    (hp : ∀ B, MeasurableSet B → ν B < ∞ → ∀ n : ℕ,
      μ {ω | N ω B = n} = ENNReal.ofReal (Real.exp (-(ν.real B))*ν.real B^n/(n.factorial:ℝ)))
    {T : X → X} (ht : Measurable T) (he : ∀ B, MeasurableSet B → ν (T ⁻¹' B) = ν B) :
    μ.map (fun ω (B : {s : Set X // MeasurableSet s}) => N ω (T ⁻¹' B.val)) =
      μ.map (fun ω (B : {s : Set X // MeasurableSet s}) => N ω B.val) := by
  let M := fun ω => (N ω).map T
  have heq (B) (hb : MeasurableSet B) (ω) : M ω B = N ω (T ⁻¹' B) := Measure.map_apply ht hb
  have hM (B) (hb : MeasurableSet B) : Measurable (fun ω => M ω B) := by
    simp_rw [heq B hb]
    exact hN _ (ht hb)
  have hm : DisjointCounts μ M := by
    intro ι _ A ha hd
    simp_rw [fun i => heq (A i) (ha i)]
    exact hn _ (fun i => T ⁻¹' A i) (fun i => ht (ha i)) (fun _ _ h => (hd h).preimage T)
  have hf (B) (hb : MeasurableSet B) (hfin : ν B < ∞) :
      μ.map (fun ω => M ω B) = μ.map (fun ω => N ω B) := by
    rw [poisson_map (hN B hb) measureReal_nonneg (hp B hb hfin)]
    apply poisson_map (hM B hb)
    intro n
    simp_rw [heq B hb]
    rw [hp _ (ht hb) (by rwa [he B hb]),measureReal_def,measureReal_def,he B hb]
  have hall (B) (hb : MeasurableSet B) :
      μ.map (fun ω => M ω B) = μ.map (fun ω => N ω B) := by
    let C := fun n => B ∩ spanningSets ν n
    have hC n : MeasurableSet (C n) := hb.inter (measurableSet_spanningSets ν n)
    have hc : Monotone C := fun _ _ h => inter_subset_inter_right _ (monotone_spanningSets ν h)
    have hu (ρ : Measure X) : ρ B = ⨆ n, ρ (C n) := by
      rw [← hc.measure_iUnion]
      simp [C,← inter_iUnion,iUnion_spanningSets]
    simp_rw [hu]
    exact law_iSup (fun n => hM _ (hC n)) (fun n => hN _ (hC n))
      (fun _ _ h _ => measure_mono (hc h)) (fun _ _ h _ => measure_mono (hc h))
      (fun n => hf _ (hC n) ((measure_mono inter_subset_right).trans_lt
        (measure_spanningSets_lt_top ν n)))
  have h := count_law hM hN hm hn hall (fun (B : {s : Set X // MeasurableSet s}) => B.val)
    (fun B => B.property)
  simpa only [fun B : {s : Set X // MeasurableSet s} => heq _ B.property] using h

end FiniteRange.Shared
