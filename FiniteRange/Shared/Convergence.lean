import FiniteRange.Shared.Rapid
import FiniteRange.Shared.LastPoint
import Mathlib.Topology.MetricSpace.Basic

/-! Qualitative convergence in probability, failure of convergence at an upper
threshold, and uniqueness of the limit at active levels. -/
open MeasureTheory Set Filter Topology

namespace FiniteRange.Shared
noncomputable section
variable {ι Ω : Type*} {F : Filter ι} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

def vanishing (F : Filter ι) [F.NeBot] : Rate F where
  small f := ∀ ε : ℝ, 0 < ε → ∀ᶠ t in F, f t < ε
  zero := fun _ h => Eventually.of_forall fun _ => h
  mono h hg ε hε := (h.and (hg ε hε)).mono fun _ hi => hi.1.trans_lt hi.2
  add hf hg ε hε := ((hf _ (half_pos hε)).and (hg _ (half_pos hε))).mono
    fun _ hi => by linarith [hi.1, hi.2]
  proper h := by
    obtain ⟨_,ht⟩ := (h 1 one_pos).exists
    exact lt_irrefl _ ht

theorem Rate.good_mono {R S : Rate F} (h : ∀ f, R.small f → S.small f) :
    S.good μ ≤ R.good μ := fun _ hs => h _ hs

theorem vanishing_good_le_rapid [F.NeBot] {L : ι → ℝ} (hL : Tendsto L F atTop) :
    (vanishing F).good μ ≤ (rapidRate hL).good μ :=
  Rate.good_mono (fun _ hf _ he => Rapid.vanish hf hL he)

theorem tendsto_in_probability_iff [F.NeBot] {X : ι × Ω → ℝ} {a : ℝ} :
    Tendsto X ((vanishing F).good μ) (𝓝 a) ↔
      ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ t in F,
        μ.real {ω | ε ≤ |X (t,ω) - a|} < δ := by
  rw [Metric.tendsto_nhds]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  have h := (vanishing F).eventually_iff μ (P := fun t ω => dist (X (t,ω)) a < ε)
  simp only [not_lt, Real.dist_eq] at h
  exact h

theorem tendsto_of_coincident {α : Type*} {G : Filter α} {X : α → ℝ}
    (h : TailBound G X) (he : upper G X = lower G X) :
    Tendsto X G (𝓝 (upper G X)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (ha.trans_eq he)
    exact (h.lower_eventually hb').mono fun _ hi => hb.trans_le hi
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    exact (h.upper_eventually hb).mono fun _ hi => hi.trans_lt hb'

/-- Failure must occur on the lower side once strict upper tails vanish. -/
theorem frequent_low [F.NeBot] {X : ι × Ω → ℝ} {R : Rate F}
    (hR : (vanishing F).good μ ≤ R.good μ)
    (hx : TailBound (R.good μ) X)
    (hf : ¬ Tendsto X ((vanishing F).good μ) (𝓝 (upper (R.good μ) X))) :
    ∃ g π : ℝ, 0 < g ∧ 0 < π ∧ ∃ᶠ t in F,
      π < μ.real {ω | X (t,ω) < upper (R.good μ) X - g} := by
  let a := upper (R.good μ) X
  by_contra! h
  apply hf
  rw [tendsto_order]
  constructor
  · intro b hb
    change b < a at hb
    let c := (a+b)/2
    have hc : ∀ᶠ z in (vanishing F).good μ, a - (a-c) ≤ X z := by
      apply ((vanishing F).lower_iff μ).mpr
      intro δ hδ
      have hg : 0 < a-c := by unfold c; linarith
      exact (h (a-c) (δ/2) hg (half_pos hδ)).mono fun _ hi => hi.trans_lt (half_lt_self hδ)
    exact hc.mono fun _ hi => lt_of_lt_of_le (by unfold c; linarith) hi
  · intro b hb
    obtain ⟨c,hc,hcb⟩ := exists_between hb
    exact ((hx.upper_eventually hc).filter_mono hR).mono fun _ hi => hi.trans_lt hcb

theorem tendsto_on_closure {P α : Type*} [PseudoMetricSpace P] {s : Set P}
    {Y : P → α → ℝ} {U : P → ℝ} {G : Filter α} {p : P}
    (hp : p ∈ closure s) (hu : ContinuousAt U p)
    (he : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in G,
      ∀ q, dist q p < δ → dist (Y p i) (Y q i) < ε)
    (ht : ∀ q ∈ s, Tendsto (Y q) G (𝓝 (U q))) :
    Tendsto (Y p) G (𝓝 (U p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h3 : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,hd⟩ := he _ h3
  obtain ⟨q,⟨hq,huq⟩,hqs⟩ := mem_closure_iff_nhds.mp hp _
    (inter_mem (Metric.ball_mem_nhds p hδ) (Metric.continuousAt_iff'.mp hu _ h3))
  filter_upwards [hd,Metric.tendsto_nhds.mp (ht q hqs) _ h3] with i hi hqi
  change dist (U q) (U p) < ε / 3 at huq
  linarith [hi q hq, dist_triangle (Y p i) (Y q i) (U p),
    dist_triangle (Y q i) (U q) (U p)]

end
end FiniteRange.Shared
