import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! One-set marginal laws. Finite counts are characterized by their masses.
On an exhaustion we pass to arbitrary measurable sets by continuity from above
of the distribution function. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem poisson_map {f : Ω → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ n : ℕ, μ {ω | f ω = n} = ENNReal.ofReal (Real.exp (-r)*r^n/(n.factorial:ℝ))) :
    μ.map f = (poissonMeasure ⟨r,hr⟩).map (Nat.cast : ℕ → ℝ≥0∞) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  symm
  apply Measure.eq_of_le_of_isProbabilityMeasure
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply (measurable_of_countable _) hs,Measure.map_apply hf hs]
  let I := (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' s
  let A := fun n : ℕ => {ω | f ω = n}
  have hd : I.PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    exact hij (by exact_mod_cast (show f ω = i from h₁).symm.trans h₂)
  have hle : (⋃ n ∈ I, A n) ⊆ f ⁻¹' s := by
    intro ω hω
    obtain ⟨n,hn,he⟩ := mem_iUnion₂.mp hω
    change f ω ∈ s
    rw [show f ω = n from he]
    exact hn
  apply le_trans _ (measure_mono hle)
  have he : (⋃ n ∈ I, ({n} : Set ℕ)) = I := by simp
  change poissonMeasure _ I ≤ _
  nth_rw 1 [← he]
  rw [measure_biUnion (to_countable I) (by simp [Set.PairwiseDisjoint,Set.Pairwise])
    (fun _ _ => measurableSet_singleton _),measure_biUnion (to_countable I) hd
    (fun n _ => hf (measurableSet_singleton (n:ℝ≥0∞)))]
  exact le_of_eq (tsum_congr fun n => by rw [poissonMeasure_singleton]; exact (hp n).symm)

theorem law_iSup {f g : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hf' : Monotone f) (hg' : Monotone g)
    (he : ∀ n, μ.map (f n) = μ.map (g n)) :
    μ.map (fun ω => ⨆ n, f n ω) = μ.map (fun ω => ⨆ n, g n ω) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (Measurable.iSup hf).aemeasurable
  apply Measure.ext_of_Iic
  intro t
  have h (u : ℕ → Ω → ℝ≥0∞) (hu : ∀ n, Measurable (u n)) (hu' : Monotone u) :
      μ.map (fun ω => ⨆ n, u n ω) (Iic t) = ⨅ n, μ.map (u n) (Iic t) := by
    have hanti : Antitone (fun n => u n ⁻¹' Iic t) :=
      fun _ _ hij ω hω => (hu' hij ω).trans hω
    have eq : (fun ω => ⨆ n, u n ω) ⁻¹' Iic t = ⋂ n, u n ⁻¹' Iic t := by
      ext
      simp [iSup_le_iff]
    rw [Measure.map_apply (Measurable.iSup hu) measurableSet_Iic,eq,
      hanti.measure_iInter (fun n => (hu n measurableSet_Iic).nullMeasurableSet)
        ⟨0,measure_ne_top μ _⟩]
    exact iInf_congr fun n => (Measure.map_apply (hu n) measurableSet_Iic).symm
  rw [h f hf hf',h g hg hg']
  simp_rw [he]

end FiniteRange.Shared
