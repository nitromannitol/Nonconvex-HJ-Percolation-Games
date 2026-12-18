import FiniteRange.HJ.TrapField
import FiniteRange.HJ.RandomField
import FiniteRange.HJ.TrapScales
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory ProbabilityTheory Metric TopologicalSpace
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The count evaluations used to read a collection of marked Poisson
processes. Each index is a type and a Borel spatial region. -/
abbrev CountIndex (d : ℕ) := ℕ × {B : Set (Space d) // MeasurableSet B}

@[reducible] def poissonSigma (N : Ω → CountIndex d → ℝ≥0∞) (E : Set (Space d)) : MeasurableSpace Ω :=
  ⨆ i : {i : CountIndex d // (i.2 : Set (Space d)) ⊆ E},
    MeasurableSpace.comap (fun ω => N ω i.val) inferInstance

/-- Counting data without a probability law, for the deterministic
locality and the comparison of two realizations of the same process. -/
structure TrapCountData (d : ℕ) (Ω : Type*) where
  points : Ω → TrapConfiguration d
  count : Ω → ℕ → Measure (Space d)
  hit_count : ∀ ω m B, MeasurableSet B →
    (count ω m B ≠ 0 ↔ (points ω m ∩ B).Nonempty)
  locallyBounded : ∀ ω, LocallyBoundedTypes (points ω)

/-- The specialization of the marked Poisson process laws used in C1
and H2. Counts are actual counting measures, allowing multiplicities;
their nonzero sets are exactly the observed configurations. -/
structure TrapPoissonLaw (μ : Measure Ω) (intensity : ℕ → ℝ) where
  points : Ω → TrapConfiguration d
  count : Ω → ℕ → Measure (Space d)
  count_measurable : ∀ m B, MeasurableSet B → Measurable (fun ω => count ω m B)
  hit_count : ∀ ω m B, MeasurableSet B →
    (count ω m B ≠ 0 ↔ (points ω m ∩ B).Nonempty)
  locallyBounded : ∀ ω, LocallyBoundedTypes (points ω)
  poisson : ∀ m ≥ 2, ∀ B, MeasurableSet B → volume B < ∞ → ∀ n : ℕ,
    μ {ω | count ω m B = n} =
      ENNReal.ofReal (Real.exp (-(intensity m * volume.real B)) *
        (intensity m * volume.real B)^n / (n.factorial:ℝ))
  independent : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
    Disjoint E F → Indep
      (poissonSigma (fun ω i => count ω i.1 i.2) E)
      (poissonSigma (fun ω i => count ω i.1 i.2) F) μ
  stationary_counts : ∀ a : Space d,
    Measure.map (fun ω (i : CountIndex d) => count ω i.1
      ((fun x => x-a) ⁻¹' (i.2 : Set (Space d)))) μ =
    Measure.map (fun ω (i : CountIndex d) => count ω i.1 i.2) μ

def TrapPoissonLaw.toData {μ : Measure Ω} {intensity : ℕ → ℝ}
    (Q : TrapPoissonLaw (d := d) μ intensity) : TrapCountData d Ω :=
  ⟨Q.points,Q.count,Q.hit_count,Q.locallyBounded⟩

/-- X8 as the locally finite, homogeneous marked-Poisson realization for
summable intensities on the nonnegative integer types starting at two.
The count law and disjoint-restriction independence are the specified
Poisson process input. -/
def PoissonX8 (d : ℕ) : Prop :=
  ∀ intensity : ℕ → ℝ, (∀ m ≥ 2, 0 < intensity m) → Summable intensity →
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ),
      @IsProbabilityMeasure Ω mΩ μ ∧ Nonempty (@TrapPoissonLaw d Ω mΩ μ intensity)

variable {μ : Measure Ω} {intensity : ℕ → ℝ}

theorem poisson_void (Q : TrapPoissonLaw (d := d) μ intensity) {m : ℕ} (hm : 2 ≤ m)
    {B : Set (Space d)} (hB : MeasurableSet B) (hfin : volume B < ∞) :
    μ {ω | ¬ (Q.points ω m ∩ B).Nonempty} =
      ENNReal.ofReal (Real.exp (-(intensity m * volume.real B))) := by
  have he : {ω | ¬ (Q.points ω m ∩ B).Nonempty} = {ω | Q.count ω m B = 0} := by
    ext ω
    simp only [mem_setOf_eq,← Q.hit_count ω m B hB,not_ne_iff]
  rw [he]
  simpa using Q.poisson m hm B hB hfin 0

theorem poisson_hit_bound [IsProbabilityMeasure μ] (Q : TrapPoissonLaw (d := d) μ intensity)
    {m : ℕ} (hm : 2 ≤ m) (hintensity : 0 ≤ intensity m) {B : Set (Space d)}
    (hB : MeasurableSet B) (hfin : volume B < ∞) :
    μ {ω | (Q.points ω m ∩ B).Nonempty} ≤ ENNReal.ofReal (intensity m * volume.real B) := by
  have hmeas : MeasurableSet {ω | ¬ (Q.points ω m ∩ B).Nonempty} := by
    have he : {ω | ¬ (Q.points ω m ∩ B).Nonempty} =
        {ω | Q.count ω m B = 0} := by
      ext ω
      simp only [mem_setOf_eq,← Q.hit_count ω m B hB,not_ne_iff]
    rw [he]
    exact (Q.count_measurable m B hB) (measurableSet_singleton _)
  have he : {ω | (Q.points ω m ∩ B).Nonempty} =
      {ω | ¬ (Q.points ω m ∩ B).Nonempty}ᶜ := by ext ω; simp
  rw [he,measure_compl hmeas (measure_ne_top μ _),measure_univ,poisson_void Q hm hB hfin]
  have hpos : 0 ≤ intensity m * volume.real B := mul_nonneg hintensity measureReal_nonneg
  have hh := Real.add_one_le_exp (-(intensity m * volume.real B))
  have hex : 1 ≤ Real.exp (-(intensity m * volume.real B)) + intensity m * volume.real B := by linarith
  apply tsub_le_iff_right.mpr
  rw [add_comm,← ENNReal.ofReal_add (Real.exp_pos _).le hpos]
  simpa using ENNReal.ofReal_le_ofReal hex

omit [MeasurableSpace Ω] in
/-- Local measurability of every finite-radius observation of the point
process. Joint spatial measurability follows from a countable base of
balls; no joint measurability of a point selection is required. -/
theorem measurable_count_hit_local (Q : TrapCountData d Ω)
    {E : Set (Space d)} (hE : MeasurableSet E) (m : ℕ) :
    @MeasurableSet (Ω × Space d)
      (poissonSigma (fun ω i => Q.count ω i.1 i.2) E |>.prod inferInstance)
      {z | ∃ y ∈ Q.points z.1 m ∩ E, ‖y-z.2‖ < 1/4} := by
  obtain ⟨D,hDc,hDd⟩ := exists_countable_dense (Space d)
  letI : Countable D := countable_coe_iff.mpr hDc
  let B : D × ℚ → Set (Space d) := fun i => E ∩ Metric.ball i.1 ((i.2 : ℝ))
  let A : D × ℚ → Set Ω := fun i => {ω | Q.count ω m (B i) ≠ 0}
  let V : D × ℚ → Set (Space d) := fun i => Metric.ball i.1 (1/4-(i.2 : ℝ))
  have hA : ∀ i, MeasurableSet[poissonSigma (fun ω i => Q.count ω i.1 i.2) E] (A i) := by
    intro i
    have hBi : MeasurableSet (B i) := hE.inter measurableSet_ball
    have hsub : B i ⊆ E := inter_subset_left
    have hm : @Measurable Ω ℝ≥0∞
        (poissonSigma (fun ω i => Q.count ω i.1 i.2) E) inferInstance
        (fun ω => Q.count ω m (B i)) := by
      rw [measurable_iff_comap_le]
      let j : {j : CountIndex d // (j.2 : Set (Space d)) ⊆ E} := ⟨(m,⟨B i,hBi⟩),hsub⟩
      exact le_iSup (fun j : {j : CountIndex d // (j.2 : Set (Space d)) ⊆ E} =>
        MeasurableSpace.comap (fun ω => Q.count ω j.val.1 j.val.2) inferInstance) j
    exact (hm (measurableSet_singleton _)).compl
  have he : {z : Ω × Space d | ∃ y ∈ Q.points z.1 m ∩ E, ‖y-z.2‖ < 1/4} =
      ⋃ i : D × ℚ, A i ×ˢ V i := by
    ext z
    constructor
    · rintro ⟨y,hy,hyz⟩
      let ε := (1/4-‖y-z.2‖)/4
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨b,hb,hby⟩ := hDd.exists_dist_lt y hε
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show ε < 2*ε by linarith)
      let i : D × ℚ := (⟨b,hb⟩,r)
      refine mem_iUnion.mpr ⟨i,?_,?_⟩
      · apply (Q.hit_count z.1 m (B i) (hE.inter measurableSet_ball)).mpr
        refine ⟨y,hy.1,hy.2,?_⟩
        change dist y b < (r:ℝ)
        exact hby.trans hr
      · change dist z.2 b < 1/4-(r:ℝ)
        have h := dist_triangle z.2 y b
        rw [dist_eq_norm z.2 y, norm_sub_rev z.2 y] at h
        dsimp [ε] at hr'
        linarith
    · intro hz
      obtain ⟨i,hi,hv⟩ := mem_iUnion.mp hz
      obtain ⟨y,hy,he,hyb⟩ := (Q.hit_count z.1 m (B i) (hE.inter measurableSet_ball)).mp hi
      have h := dist_triangle y (i.1:Space d) z.2
      change dist y (i.1:Space d) < (i.2:ℝ) at hyb
      change dist z.2 (i.1:Space d) < 1/4-(i.2:ℝ) at hv
      rw [dist_comm z.2] at hv
      rw [dist_eq_norm] at h
      exact ⟨y,⟨hy,he⟩,by linarith⟩
  rw [he]
  letI : MeasurableSpace Ω := poissonSigma (fun ω i => Q.count ω i.1 i.2) E
  exact MeasurableSet.iUnion fun i => (hA i).prod measurableSet_ball

theorem measurable_poisson_hit_local (Q : TrapPoissonLaw (d := d) μ intensity)
    {E : Set (Space d)} (hE : MeasurableSet E) (m : ℕ) :
    @MeasurableSet (Ω × Space d)
      ((poissonSigma (fun ω i => Q.count ω i.1 i.2) E).prod inferInstance)
      {z | ∃ y ∈ Q.points z.1 m ∩ E, ‖y-z.2‖ < 1/4} :=
  measurable_count_hit_local Q.toData hE m

end FiniteRange.HJ
