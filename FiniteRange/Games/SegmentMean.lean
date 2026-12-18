import FiniteRange.Games.OnePlayerGroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! O2: under ergodicity of every nonzero displacement, a fixed-endpoint
segment limit is its deterministic supremum of expected normalized
segment rewards. Consequently the unrestricted limit is the supremum
over the expected totals of all feasible nonzero endpoint pairs. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [Countable X]
variable [Fintype A] [Nonempty A] [DecidableEq A]

theorem segmentAverage_measurable (q : A → X) (s : Multiset A) (n : ℕ) :
    Measurable (fun g : X → A → ℝ => segmentAverage q g 0 s n) :=
  (endpointTotal_measurable q id measurable_id (n*s.card) 0 (0+n • templateDisplacement q s)).div_const _

theorem segmentAverage_integrable (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (s : Multiset A) (n : ℕ) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i ∧ g x i≤B) :
    Integrable (fun g => segmentAverage q g 0 s n) μ :=
  Integrable.of_mem_Icc _ _ (segmentAverage_measurable q s n).aemeasurable
    (hpay.mono fun g hg => segmentAverage_range q g hB hg 0 s n)

theorem segment_deterministic_mean (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (s : Multiset A) (hs : templateDisplacement q s≠0)
    {B : ℝ} (hB : 0≤B) (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B)
    (herg : Ergodic (shiftField (templateDisplacement q s)) μ)
    (hX14 : X14Subadditive μ) :
    ∃ v : ℝ, 0≤v ∧ v≤B ∧
      (∀ᵐ g ∂μ, Tendsto (segmentAverage q g 0 s) atTop (𝓝 v)) ∧
      (∀ n : ℕ, 0<n → (∫ g, segmentAverage q g 0 s n ∂μ)≤v) ∧
      Tendsto (fun n => ∫ g, segmentAverage q g 0 s n ∂μ) atTop (𝓝 v) := by
  obtain ⟨V,hVi,hVinv,hlim,hMean⟩ := segment_limit_data_ae μ q s hs hB hpay herg.toMeasurePreserving hX14
  obtain ⟨a,ha⟩ := herg.ae_eq_const_of_ae_eq_comp₀ hVi.aemeasurable.nullMeasurable hVinv
  have hcard : 0<s.card := by
    by_contra! h
    have he : s=0 := Multiset.card_eq_zero.mp (by omega)
    exact hs (by simp [he,templateDisplacement])
  have hcard' : (0:ℝ)<s.card := by exact_mod_cast hcard
  let v := -a/(s.card:ℝ)
  have hc : ∀ᵐ g ∂μ, Tendsto (segmentAverage q g 0 s) atTop (𝓝 v) := by
    filter_upwards [ha,hlim] with g hg h
    change Tendsto (segmentAverage q g 0 s) atTop (𝓝 (-a/(s.card:ℝ)))
    rwa [hg] at h
  obtain ⟨g,hg,hg'⟩ := (hpay.and hc).exists
  have hr : 0≤v∧v≤B := ⟨ge_of_tendsto hg' (Eventually.of_forall fun n =>
    (segmentAverage_range q g hB hg 0 s n).1),le_of_tendsto hg' (Eventually.of_forall fun n =>
    (segmentAverage_range q g hB hg 0 s n).2)⟩
  refine ⟨v,hr.1,hr.2,hc,?_,?_⟩
  · have hav : (∫ g, V g ∂μ)=a := by rw [integral_congr_ae ha]; simp
    rw [hav] at hMean
    let E := {b : ℝ | ∃ n : ℕ, 0<n ∧
        b=(∫ g, -endpointTotal q g (n*s.card) 0 (n • templateDisplacement q s) ∂μ)/n}
    have he (n : ℕ) (hn : 0<n) :
        (∫ g, -endpointTotal q g (n*s.card) 0 (n • templateDisplacement q s) ∂μ)/n =
        -(∫ g, segmentAverage q g 0 s n ∂μ)*s.card := by
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      simp only [segmentAverage,zero_add,integral_div,integral_neg,Nat.cast_mul]
      field_simp
    have hE : BddBelow E := by
      refine ⟨-B*s.card,?_⟩
      rintro b ⟨n,hn,rfl⟩
      rw [he n hn]
      have h := integral_mono_ae (segmentAverage_integrable μ q s n hB hpay)
        (integrable_const B) (hpay.mono fun g hg => (segmentAverage_range q g hB hg 0 s n).2)
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
      nlinarith [mul_le_mul_of_nonneg_right h hcard'.le]
    intro n hn
    have hlo : a≤(∫ g, -endpointTotal q g (n*s.card) 0 (n • templateDisplacement q s) ∂μ)/n := by
      change a=sInf E at hMean
      rw [hMean]
      exact csInf_le hE ⟨n,hn,rfl⟩
    rw [he n hn] at hlo
    exact (le_div_iff₀ hcard').mpr (by linarith)
  · have h := tendsto_integral_of_dominated_convergence (fun (_ : X → A → ℝ) => B)
      (fun n => (segmentAverage_measurable q s n).aemeasurable.aestronglyMeasurable)
      (integrable_const B) (fun n => hpay.mono fun g hg => by
        rw [Real.norm_of_nonneg (segmentAverage_range q g hB hg 0 s n).1]
        exact (segmentAverage_range q g hB hg 0 s n).2) hc
    simpa using h

/-- The feasible endpoint means are bounded by the deterministic limit
and approach it from below. The limit therefore equals their supremum. -/
theorem onePlayer_expected_segment_sup (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (rule : Rule) {B : ℝ} (hB : 0≤B)
    (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i∧g x i≤B) (hmove : ∃ i, q i≠0)
    (hstat : ∀ z, MeasurePreserving (shiftField z) μ μ)
    (herg : ∀ z≠0, Ergodic (shiftField z) μ) (hX14 : X14Subadditive μ) :
    ∃ v : ℝ, 0≤v ∧ v≤B ∧
      (∀ᵐ g ∂μ, ∀ x, Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop (𝓝 v)) ∧
      (∀ s, templateDisplacement q s≠0 → ∀ j : ℕ, 0<j →
        (∫ g, segmentAverage q g 0 s j ∂μ)≤v) ∧
      (∀ ε>0, ∃ s : Multiset A, templateDisplacement q s≠0 ∧ ∃ j : ℕ, 0<j ∧
        v-ε<(∫ g, segmentAverage q g 0 s j ∂μ)) := by
  classical
  let S := {s : Multiset A | templateDisplacement q s≠0}
  have hseg (s : S) := segment_deterministic_mean μ q s s.property hB hpay
    (herg _ s.property) hX14
  choose v hv₀ hvB hconv hupper hmean using hseg
  let V := sSup (Set.range v)
  have hS : Nonempty ↥S := by
    obtain ⟨i,hi⟩ := hmove
    exact ⟨⟨{i},by simpa [S,templateDisplacement] using hi⟩⟩
  have hne : (Set.range v).Nonempty := Set.range_nonempty _
  have hbd : BddAbove (Set.range v) := ⟨B,by rintro _ ⟨s,rfl⟩; exact hvB s⟩
  have hV : 0≤V∧V≤B := ⟨(hv₀ (Classical.choice hS)).trans (le_csSup hbd ⟨_,rfl⟩),
    csSup_le hne (by rintro _ ⟨s,rfl⟩; exact hvB s)⟩
  have h0 : ∀ᵐ g ∂μ, Tendsto (fun n => (singlePlayerGame q g).average rule n 0) atTop (𝓝 V) := by
    filter_upwards [ae_all_iff.mpr hconv,hpay] with g hg hp
    let f : Multiset A → ℝ := fun s => if h : s∈S then v ⟨s,h⟩ else 0
    have hf (s : Multiset A) (hs : templateDisplacement q s≠0) :
        Tendsto (segmentAverage q g 0 s) atTop (𝓝 (f s)) := by
      simpa [f,show s∈S from hs] using hg ⟨s,hs⟩
    have he : f '' {s | templateDisplacement q s≠0}=Set.range v := by
      ext a
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨⟨s,hs⟩,by simp [f,show s∈S from hs]⟩
      · rintro ⟨s,rfl⟩
        exact ⟨s,s.property,by simp [f,s.property]⟩
    simpa [he,V] using onePlayer_limit_from_segments q g hB hp hmove rule 0 f hf
  have hall (x : X) : ∀ᵐ g ∂μ, Tendsto (fun n => (singlePlayerGame q g).average rule n x) atTop (𝓝 V) := by
    filter_upwards [(hstat x).quasiMeasurePreserving.ae h0] with g hg
    simpa only [Game.average,singlePlayer_total_shift,zero_add] using hg
  refine ⟨V,hV.1,hV.2,ae_all_iff.mpr hall,?_,?_⟩
  · intro s hs j hj
    exact (hupper ⟨s,hs⟩ j hj).trans (le_csSup hbd ⟨⟨s,hs⟩,rfl⟩)
  · intro ε hε
    obtain ⟨a,⟨s,rfl⟩,hs⟩ := exists_lt_of_lt_csSup hne (show V-ε/2<V by linarith)
    have h := (tendsto_order.mp (hmean s)).1 (V-ε) (by linarith)
    obtain ⟨j,hj⟩ := (h.and (eventually_ge_atTop 1)).exists
    exact ⟨s,s.property,j,by omega,hj.1⟩

end
end FiniteRange.Games
