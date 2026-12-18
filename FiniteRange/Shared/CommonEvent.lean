import FiniteRange.Shared.LogTail

/-! Passing from later-time estimates to a single event. Since the estimates
already cover all later times, we only use monotonicity of outer measure. -/
open MeasureTheory Filter
namespace FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ae_eventually_of_later {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {P : Ω → ι → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∃ t, μ.real {ω | ∃ s ≥ t, ¬ P ω s} < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, P ω t := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  by_contra! hp
  obtain ⟨t,ht⟩ := h _ hp
  refine ht.not_ge (measureReal_mono ?_)
  intro ω hω
  by_contra! hn
  apply hω
  exact eventually_atTop.mpr ⟨t, fun s hs => by
    by_contra hns
    exact hn ⟨s,hs,hns⟩⟩

/-- Later-time form of the affine estimate at fixed tolerance. -/
def AffineFailure {E : Type*} [Norm E] (X : Ω → ℝ → E → E → ℝ) (U : E → ℝ)
    (P J ε t : ℝ) : Set Ω :=
  {ω | ∃ s ≥ t, ∃ x p : E, ‖x‖ ≤ J*s ∧ ‖p‖ ≤ P ∧ ε < |X ω s x p - U p|}

/-- The affine event in HJ §2.5. This implication needs only the l=1 estimate. -/
theorem ae_uniform_affine {E : Type*} [Norm E] {X : Ω → ℝ → E → E → ℝ} {U : E → ℝ}
    (h : ∀ P J ε : ℝ, 0 ≤ P → 0 ≤ J → 0 < ε →
      LogTail 1 (fun t => μ.real (AffineFailure X U P J ε t))) :
    ∀ᵐ ω ∂μ, ∀ P J ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      ∀ x p : E, ‖x‖ ≤ J*t → ‖p‖ ≤ P → |X ω t x p - U p| < ε := by
  have hc : ∀ᵐ ω ∂μ, ∀ n k : ℕ, ∀ᶠ t : ℝ in atTop,
      ∀ x p : E, ‖x‖ ≤ n*t → ‖p‖ ≤ n → |X ω t x p - U p| ≤ 1/((k:ℝ)+1) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ae_eventually_of_later ?_
    intro δ hδ
    have hh := h n n (1/((k:ℝ)+1)) (by positivity) (by positivity) (by positivity)
    obtain ⟨t,ht⟩ := (Rapid.vanish hh (logPower_tendsto one_ne_zero) hδ).exists
    refine ⟨t, lt_of_le_of_lt (measureReal_mono ?_) ht⟩
    rintro ω ⟨s,hs,hbad⟩
    push Not at hbad
    exact ⟨s,hs,hbad⟩
  filter_upwards [hc] with ω hω P J ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max P J)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω n k, eventually_ge_atTop 0] with t ht ht0 x p hx hp
  exact (ht x p (hx.trans (mul_le_mul_of_nonneg_right ((le_max_right P J).trans hn.le) ht0))
    (hp.trans ((le_max_left P J).trans hn.le))).trans_lt hk

end FiniteRange.Shared
