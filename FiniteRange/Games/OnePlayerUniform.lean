import FiniteRange.Games.GeneratorBoxes

/-! O2: on an arbitrary bounded stationary law, the random unrestricted
one-player limit is invariant on its move group. The generator-box
extension gives a single almost-sure uniform event over every finite
list of signed generator coordinates. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Countable X]
variable [Fintype A] [Nonempty A] [DecidableEq A]

theorem generatorBox_sum_mem (q : A → X) (is : List A) (hnd : is.Nodup) (r : ℕ)
    (m : A → ℤ) (hm : ∀ i∈is, |m i|≤r) :
    (∑ i∈is.toFinset, m i • q i)∈generatorBox q is r := by
  induction is with
  | nil => simp [generatorBox]
  | cons i is ih =>
    have hn := List.nodup_cons.mp hnd
    simp only [List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hn.1)]
    apply Set.mem_setOf.mpr
    refine ⟨m i,hm i (by simp),∑ j∈is.toFinset,m j • q j,ih hn.2 (fun j hj => hm j (by simp [hj])),?_⟩
    abel

theorem closure_range_integer_sum (q : A → X) (x : X) (hx : x∈AddSubgroup.closure (Set.range q)) :
    ∃ m : A → ℤ, x=∑ i, m i • q i := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨fun j => if j=i then 1 else 0,?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  | zero => exact ⟨fun _ => 0,by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨m,hm⟩ := ihx
    obtain ⟨n,hn⟩ := ihy
    refine ⟨fun i => m i+n i,?_⟩
    simp only [add_zsmul,Finset.sum_add_distrib,← hm,← hn]
  | neg x _ ih =>
    obtain ⟨m,hm⟩ := ih
    exact ⟨fun i => -m i,by simp only [neg_zsmul,Finset.sum_neg_distrib,← hm]⟩

theorem onePlayer_uniform_generatorBoxes (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (rule : Rule) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B) (hmove : ∃ i, q i≠0)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (hX14 : X14Subadditive μ) (hX6 : X6Pointwise μ) :
    ∃ v : (X → A → ℝ) → ℝ, Measurable v∧
      (∀ᵐ g ∂μ, ∀ z∈AddSubgroup.closure (Set.range q), v (shiftField z g)=v g) ∧
      (∀ᵐ g ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N,
        ∀ m : A→ℤ, (∀ i, |m i|≤D*n) →
        |(singlePlayerGame q g).average rule n (∑ i, m i • q i)-v g|≤ε) := by
  classical
  let V := fun g => onePlayerLimit q rule g 0
  have hall := all_start_limit_ae μ q hmove rule hB hpay hstat hX14
  have hstep := onePlayer_limits_equal_moves μ q rule hB hpay hstat hall
  have hm : AEMeasurable V μ := onePlayerLimit_aemeasurable μ q rule 0 (hall.mono fun _ h => h 0)
  let v := hm.mk V
  have hv : Measurable v := hm.measurable_mk
  have he : V=ᵐ[μ] v := hm.ae_eq_mk
  have hshift : ∀ᵐ g ∂μ, ∀ z∈AddSubgroup.closure (Set.range q), v (shiftField z g)=v g := by
    have hh := ae_all_iff.mpr (fun z : X => (hstat z).quasiMeasurePreserving.ae he)
    filter_upwards [hstep,he,hh] with g hg he' hh' z hz
    change V g=v g at he'
    have hez := hh' z
    change V (shiftField z g)=v (shiftField z g) at hez
    rw [← he',← hez]
    change onePlayerLimit q rule (shiftField z g) 0=onePlayerLimit q rule g 0
    rw [onePlayerLimit_shift]
    exact onePlayer_limit_group q g rule hg z hz 0
  have hboxes (is : List A) : ∀ᵐ g ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ y∈generatorBox q is (D*n),
      |(singlePlayerGame q g).average rule n y-v g|≤ε := by
    induction is with
    | nil =>
      filter_upwards [hall,he] with g hg he' D ε hε
      have hh := hg 0
      change onePlayerLimit q rule g 0=v g at he'
      rw [he'] at hh
      obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hh ε hε)
      refine ⟨N,?_⟩
      intro n hn y hy
      have hy' : y=0 := hy
      subst y
      exact le_of_lt (by simpa [Real.dist_eq] using hN n hn)
    | cons i is ih =>
      apply generatorBox_step μ q rule i is v hv hB hpay (hstat (q i)) _ hX6 ih
      filter_upwards [hshift] with g hg j
      exact hg _ ((AddSubgroup.closure (Set.range q)).zsmul_mem (AddSubgroup.subset_closure ⟨i,rfl⟩) j)
  refine ⟨v,hv,hshift,?_⟩
  let is := (Finset.univ : Finset A).toList
  filter_upwards [hboxes is] with g hg D ε hε
  obtain ⟨N,hN⟩ := hg D ε hε
  refine ⟨N,?_⟩
  intro n hn m hm
  have h := generatorBox_sum_mem q is (Finset.nodup_toList _) (D*n) m (fun i _ => hm i)
  have h' : (∑ i : A,m i • q i)∈generatorBox q is (D*n) := by simpa [is] using h
  exact hN n hn _ h'

end
end FiniteRange.Games
