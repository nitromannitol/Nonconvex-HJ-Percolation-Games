import FiniteRange.HJ.MarkedPoisson
import FiniteRange.Shared.PoissonTranslation

/-! Stationarity of the marked process follows from the Poisson input
by decomposing finite families of overlapping sets into disjoint cells. -/
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {intensity : ℕ → ℝ}

theorem marked_sigmaFinite (d : ℕ) (intensity : ℕ → ℝ) :
    SigmaFinite (markedIntensity d intensity) := by
  let B := fun i : ℕ × ℕ => {i.1} ×ˢ spanningSets (volume : Measure (Space d)) i.2
  refine Measure.sigmaFinite_of_countable (countable_range B) ?_ ?_
  · rintro _ ⟨i,rfl⟩
    unfold B
    rw [markedIntensity_slice _ _ (measurableSet_spanningSets _ _)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_spanningSets_lt_top _ _)
  rw [sUnion_range]
  apply eq_univ_of_forall
  rintro ⟨m,x⟩
  obtain ⟨n,hn⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets (volume : Measure (Space d))) x
  exact mem_iUnion.mpr ⟨(m,n),rfl,hn⟩

theorem RawMarkedPoisson.disjointCounts (N : RawMarkedPoisson (d := d) μ intensity) :
    DisjointCounts μ N.count := by
  classical
  intro ι _ A hA hd
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hlocal (i : ι) (hi : MeasurableSet (sets i)) (U) (hu : A i ⊆ U) :
      MeasurableSet[markedPoissonSigma N.count U]
        ((fun ω => N.count ω (A i)) ⁻¹' sets i) := by
    have hm : @Measurable Ω ℝ≥0∞ (markedPoissonSigma N.count U) inferInstance
        (fun ω => N.count ω (A i)) := by
      rw [measurable_iff_comap_le]
      exact le_iSup (fun j : {j : MarkedCountIndex d // (j : Set (MarkSpace d)) ⊆ U} =>
        MeasurableSpace.comap (fun ω => N.count ω j.val) inferInstance) ⟨⟨A i,hA i⟩,hu⟩
    exact hm hi
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let U := ⋃ j ∈ S, A j
    have hu : MeasurableSet U := MeasurableSet.biUnion S.countable_toSet fun j _ => hA j
    have hdis : Disjoint (A i) U := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
      exact hd (by rintro rfl; contradiction)
    have h₁ := hlocal i (hsets i (Finset.mem_insert_self _ _)) _ Set.Subset.rfl
    have h₂ : MeasurableSet[markedPoissonSigma N.count U]
        (⋂ j ∈ S, (fun ω => N.count ω (A j)) ⁻¹' sets j) :=
      MeasurableSet.biInter S.countable_toSet fun j hj =>
        hlocal j (hsets j (Finset.mem_insert_of_mem hj)) U
          (subset_iUnion₂ (s := fun j (_ : j ∈ S) => A j) j hj)
    have hs := (N.independent _ _ (hA i) hu hdis).indepSet_of_measurableSet h₁ h₂
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,hs.measure_inter_eq_mul,
      ih (fun j hj => hsets j (Finset.mem_insert_of_mem hj))]

theorem RawMarkedPoisson.stationary_counts (N : RawMarkedPoisson (d := d) μ intensity) (a : Space d) :
    μ.map (fun ω (A : MarkedCountIndex d) =>
      N.count ω ((fun z : MarkSpace d => (z.1,z.2-a)) ⁻¹' A.val)) =
    μ.map (fun ω (A : MarkedCountIndex d) => N.count ω A.val) := by
  haveI := marked_sigmaFinite d intensity
  exact poisson_invariance N.count_measurable N.disjointCounts N.poisson
    (measurable_fst.prodMk (measurable_snd.sub measurable_const))
    (fun _ h => markedIntensity_translation intensity a h)

end FiniteRange.HJ
