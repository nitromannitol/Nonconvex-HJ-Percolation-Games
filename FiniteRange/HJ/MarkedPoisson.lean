import FiniteRange.HJ.TrapPoisson
import Mathlib.MeasureTheory.Measure.Prod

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

theorem markedIntensity_slice (intensity : ℕ → ℝ) (m : ℕ) {B : Set (Space d)}
    (hB : MeasurableSet B) :
    markedIntensity d intensity ({m} ×ˢ B) = ENNReal.ofReal (intensity m)*volume B := by
  have hm (j : ℕ) : Measurable (fun x : Space d => (j,x)) := measurable_const.prodMk measurable_id
  rw [markedIntensity,Measure.sum_apply _ ((measurableSet_singleton m).prod hB)]
  rw [tsum_eq_single m]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (hm m)
      ((measurableSet_singleton m).prod hB)]
    simp
  · intro j hne
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (hm j)
      ((measurableSet_singleton m).prod hB)]
    simp [hne]

theorem markedIntensity_translation (intensity : ℕ → ℝ) (a : Space d)
    {A : Set (MarkSpace d)} (hA : MeasurableSet A) :
    markedIntensity d intensity ((fun z => (z.1,z.2-a)) ⁻¹' A) = markedIntensity d intensity A := by
  have hm : Measurable (fun z : MarkSpace d => (z.1,z.2-a)) :=
    measurable_fst.prodMk (measurable_snd.sub measurable_const)
  rw [markedIntensity,Measure.sum_apply _ (hm hA),Measure.sum_apply _ hA]
  apply tsum_congr
  intro m
  have hj : Measurable (fun x : Space d => (m,x)) := measurable_const.prodMk measurable_id
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hj (hm hA),
    Measure.smul_apply,smul_eq_mul,Measure.map_apply hj hA]
  congr 1
  have he : (fun x : Space d => (m,x)) ⁻¹' ((fun z : MarkSpace d => (z.1,z.2-a)) ⁻¹' A) =
      (fun x : Space d => x-a) ⁻¹' ((fun x : Space d => (m,x)) ⁻¹' A) := rfl
  rw [he]
  exact (measurePreserving_add_right (volume : Measure (Space d)) (-a)).measure_preimage
    (((measurable_const.prodMk measurable_id) hA).nullMeasurableSet) |>.trans (by rfl)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {intensity : ℕ → ℝ}

def RawMarkedPoisson.typeCount (N : RawMarkedPoisson (d := d) μ intensity)
    (ω : Ω) (m : ℕ) : Measure (Space d) :=
  Measure.map Prod.snd ((N.count ω).restrict ({m} ×ˢ Set.univ))

omit [IsProbabilityMeasure μ] in
theorem RawMarkedPoisson.typeCount_apply (N : RawMarkedPoisson (d := d) μ intensity)
    (ω : Ω) (m : ℕ) {B : Set (Space d)} (hB : MeasurableSet B) :
    N.typeCount ω m B = N.count ω ({m} ×ˢ B) := by
  unfold RawMarkedPoisson.typeCount
  rw [Measure.map_apply measurable_snd hB,Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext z
  simp [and_comm]

omit [IsProbabilityMeasure μ] in
theorem RawMarkedPoisson.hit_type (N : RawMarkedPoisson (d := d) μ intensity)
    (ω : Ω) (m : ℕ) {B : Set (Space d)} (hB : MeasurableSet B) :
    N.typeCount ω m B ≠ 0 ↔ (N.points ω m ∩ B).Nonempty := by
  rw [N.typeCount_apply ω m hB,N.hit_count ω _ ((measurableSet_singleton m).prod hB)]
  constructor
  · rintro ⟨j,x,hx,hj,hB'⟩
    have he : j=m := hj
    subst j
    exact ⟨x,hx,hB'⟩
  · rintro ⟨x,hx,hB'⟩
    exact ⟨m,x,hx,by simp,hB'⟩

omit [IsProbabilityMeasure μ] in
theorem RawMarkedPoisson.type_poisson (N : RawMarkedPoisson (d := d) μ intensity)
    (m : ℕ) (hIntensity : 0 ≤ intensity m) {B : Set (Space d)} (hB : MeasurableSet B)
    (hfin : volume B < ∞) (n : ℕ) :
    μ {ω | N.typeCount ω m B = n} =
      ENNReal.ofReal (Real.exp (-(intensity m * volume.real B)) *
        (intensity m * volume.real B)^n/(n.factorial:ℝ)) := by
  have hslice : markedIntensity d intensity ({m} ×ˢ B) < ∞ := by
    rw [markedIntensity_slice intensity m hB]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  simp_rw [N.typeCount_apply _ m hB]
  rw [N.poisson _ ((measurableSet_singleton m).prod hB) hslice n]
  simp only [measureReal_def,markedIntensity_slice intensity m hB,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hIntensity]

omit [IsProbabilityMeasure μ] in
theorem RawMarkedPoisson.type_void (N : RawMarkedPoisson (d := d) μ intensity)
    (m : ℕ) (hIntensity : 0 ≤ intensity m) {B : Set (Space d)} (hB : MeasurableSet B)
    (hfin : volume B < ∞) :
    μ {ω | ¬ (N.points ω m ∩ B).Nonempty} =
      ENNReal.ofReal (Real.exp (-(intensity m*volume.real B))) := by
  have he : {ω | ¬ (N.points ω m ∩ B).Nonempty} = {ω | N.typeCount ω m B = 0} := by
    ext ω
    simp only [mem_setOf_eq,← N.hit_type ω m hB,not_ne_iff]
  rw [he]
  simpa using N.type_poisson m hIntensity hB hfin 0

theorem RawMarkedPoisson.type_hit_bound (N : RawMarkedPoisson (d := d) μ intensity)
    (m : ℕ) (hIntensity : 0 ≤ intensity m) {B : Set (Space d)} (hB : MeasurableSet B)
    (hfin : volume B < ∞) :
    μ {ω | (N.points ω m ∩ B).Nonempty} ≤ ENNReal.ofReal (intensity m*volume.real B) := by
  have hm : MeasurableSet {ω | ¬ (N.points ω m ∩ B).Nonempty} := by
    have he : {ω | ¬ (N.points ω m ∩ B).Nonempty} = {ω | N.count ω ({m} ×ˢ B) = 0} := by
      ext ω
      simp only [mem_setOf_eq,← N.hit_type ω m hB,not_ne_iff,N.typeCount_apply ω m hB]
    rw [he]
    exact (N.count_measurable _ ((measurableSet_singleton m).prod hB)) (measurableSet_singleton _)
  have he : {ω | (N.points ω m ∩ B).Nonempty} = {ω | ¬ (N.points ω m ∩ B).Nonempty}ᶜ := by
    ext ω
    simp
  rw [he,measure_compl hm (measure_ne_top μ _),measure_univ,N.type_void m hIntensity hB hfin]
  have hpos : 0 ≤ intensity m*volume.real B := mul_nonneg hIntensity measureReal_nonneg
  have hh := Real.add_one_le_exp (-(intensity m*volume.real B))
  have hex : 1 ≤ Real.exp (-(intensity m*volume.real B))+intensity m*volume.real B := by linarith
  apply tsub_le_iff_right.mpr
  rw [add_comm,← ENNReal.ofReal_add (Real.exp_pos _).le hpos]
  simpa using ENNReal.ofReal_le_ofReal hex

/-- Summability of intensities yields local boundedness of types on one
probability-one event, by Borel–Cantelli on countably many expanding
integer balls. -/
theorem RawMarkedPoisson.locallyBounded_ae (N : RawMarkedPoisson (d := d) μ intensity)
    (hIntensity : ∀ m, 0 ≤ intensity m) (hs : Summable intensity) :
    ∀ᵐ ω ∂μ, LocallyBoundedTypes (N.points ω) := by
  have hgood : ∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      ¬ (N.points ω m ∩ Metric.ball (0 : Space d) (n:ℝ)).Nonempty := by
    intro n
    let B := Metric.ball (0 : Space d) (n:ℝ)
    have hB : MeasurableSet B := measurableSet_ball
    let A : ℕ → Set Ω := fun m => {ω | (N.points ω m ∩ B).Nonempty}
    have hb : ∀ m, μ (A m) ≤ ENNReal.ofReal (intensity m*volume.real B) :=
      fun m => N.type_hit_bound m (hIntensity m) hB measure_ball_lt_top
    have hsum : Summable (fun m => intensity m*volume.real B) := hs.mul_right _
    have hh := ENNReal.tsum_le_tsum hb
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (hIntensity m) measureReal_nonneg) hsum] at hh
    exact ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh)
  filter_upwards [ae_all_iff.mpr hgood] with ω hω
  intro y R
  obtain ⟨n,hn⟩ := exists_nat_gt (‖y‖+R)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hω n)
  refine ⟨m,?_⟩
  intro j hj
  by_contra! h
  obtain ⟨hj,z,hz,hzy⟩ := hj
  apply hm j h.le
  refine ⟨z,hz,?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  have hh := norm_le_norm_sub_add z y
  linarith

end FiniteRange.HJ
