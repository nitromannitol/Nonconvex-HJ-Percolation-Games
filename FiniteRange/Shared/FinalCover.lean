import FiniteRange.Shared.ContactStep
import FiniteRange.Shared.EvolutionBounds

/-! The last, polynomial-cost cover in HJ G3. -/
open Filter Set MeasureTheory Metric
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d l : ℕ} {M P v c η t R : ℝ} {p q : Space d}
  {b : Ω → ℝ → Space d → Space d → ℝ}

theorem contact_cover (hM : 1 ≤ M) (ht : 1 ≤ t) (hR : 1 ≤ R)
    (hstat : ∀ a, μ.real (contactEvent b M P R v c q a) =
      μ.real (contactEvent b M P R v c q 0))
    (h : ∀ ω, c+η < b ω t 0 p → ∃ y, ‖y‖ ≤ M*t ∧ ContactAt (b ω) M P R v c q y) :
    μ.real {ω | c+η < b ω t 0 p} ≤
      (2*M*(d+1 : ℝ)+1)^d * t^d * μ.real (contactEvent b M P R v c q 0) := by
  have hd : 0 < (d+1 : ℝ) := by positivity
  have hm := zero_lt_one.trans_le hM
  have ht0 := zero_lt_one.trans_le ht
  obtain ⟨S,_,hcard,hcover⟩ := euclidean_grid (d := d)
    {x | ‖x‖ ≤ M*t} (R := M*t) (by positivity) (div_pos zero_lt_one hd) (fun _ hx => hx)
  rw [mul_div_cancel₀ _ hd.ne'] at hcover
  refine le_trans (cover_probability (E := contactEvent b M P R v c q)
    S ?_ (fun a _ => (hstat a).le)) (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  · intro ω hω
    obtain ⟨y,hy,hc⟩ := h ω hω
    obtain ⟨a,ha,hya⟩ := hcover y hy
    exact ⟨a,ha,y,hya.trans hR,hc⟩
  rw [← mul_pow]
  apply hcard.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [div_div_eq_mul_div,div_one]
  linarith

theorem slope_tail (hl : l ≠ 0) (hM : 0 ≤ M)
    (h : AffineLaw μ (fun ξ u x ω => b ω u x ξ))
    (hc : levelU μ hl (fun ξ u x ω => b ω u x ξ) q < c) :
    LogTail l (fun s => μ.real (slopeEvent b (M*s) c s q 0)) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hc
  have hg : ∀ z : ({q} : Set (Space d)),
      levelU μ hl (fun ξ u x ω => b ω u x ξ) z < a := by
    intro z
    rwa [show z.val = q from z.property]
  refine Rapid.mono (h.upper_later hl isCompact_singleton (continuous_const (y := a))
    hg hM (zero_le_one : (0:ℝ) ≤ 1)) (Eventually.of_forall fun s => ?_)
  apply measureReal_mono _ (measure_ne_top μ _)
  rintro ω ⟨z,hz,hb⟩
  rw [dist_zero_right] at hz
  exact ⟨s,le_rfl,z,by rwa [Real.rpow_one],⟨q,rfl⟩,ha'.trans_le hb⟩

theorem small_radius {C : ℝ} (hC : 0 < C) (hη : 0 < η) (_hM : 0 < M) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, s^2 ≤ t → M*s < η*t/C := by
  filter_upwards [eventually_gt_atTop ((M*C/η)^2)] with t ht s hs
  have h : (M*C/η) * s < t := by nlinarith [sq_nonneg (M*C/η-s)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hη] at h
  rw [lt_div_iff₀ hC]
  linarith

end FiniteRange.HJ
