import FiniteRange.Shared.AffineLaw

/-! HJ G4. Prior-order estimates for the slopes used on every ring and
the current-order lower bound outside the support-function patch. -/
open Filter MeasureTheory Set Topology Real
namespace FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω} {a b : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem low_slope (h : AffineLaw μ X) (hl : k+1 ≠ 0)
    (hact : ∀ p, Active (levelV μ hl X) p →
      Tendsto (origin X p) ((vanishing atTop).good μ) (𝓝 (levelV μ hl X p)))
    (ha : ¬ Plateau (levelV μ hl X) a) (hab : a < b)
    {q : V} (hq : levelV μ hl X q = a ∨ levelU μ hl X q < b) :
    ∀ᶠ z in (vanishing atTop).good μ, origin X q z ≤ b := by
  rcases hq with hq | hq
  · have hq' : Active (levelV μ hl X) q := fun hn =>
      ha ⟨q,by rwa [← hq]⟩
    exact ((hact q hq').eventually (gt_mem_nhds (hq.trans_lt hab))).mono fun _ hz => hz.le
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  exact ((h.bounded_origin R q).upper_eventually hq).filter_mono
    (vanishing_good_le_rapid (logPower_tendsto hl))

theorem previous_error (h : AffineLaw μ X)
    (prev : ∀ hk : k ≠ 0, levelU μ hk X = levelV μ hk X) {q : V}
    (hb : ∀ᶠ z in (vanishing atTop).good μ, origin X q z ≤ b) {c : ℝ} (hc : b < c) :
    LogTail k (fun t => μ.real {ω | c < X q t 0 ω}) := by
  by_cases hk : k = 0
  · subst k
    have he := ((vanishing atTop).upper_iff μ).mp hb
    intro A _
    filter_upwards [he (exp (-A)) (exp_pos _)] with t ht
    simp only [pow_zero,mul_one]
    exact le_trans (measureReal_mono (fun ω hω => hc.trans hω) (measure_ne_top μ _)) ht.le
  have ht : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  let R := strong ht hk
  have he := strong_limit μ ht hk (h.bounded_origin R q) (congrFun (prev hk) q)
  have hq := le_of_tendsto he hb
  exact (R.upper_iff μ).mp ((h.bounded_origin R q).upper_eventually (hq.trans_lt hc))

theorem outside_error (h : AffineLaw μ X) (hk : k ≠ 0)
    {Q : Set V} (hQ : IsCompact Q) (hb : ∀ q ∈ Q, b < levelV μ hk X q) :
    LogTail k (fun T => μ.real {ω | ∃ t ≥ T ^ ((1:ℝ)/4), ∃ x : V, ‖x‖ ≤ T*t ∧
      ∃ q ∈ Q, X q t x ω < b}) := by
  have he := h.lower_later hk hQ (continuous_const (y := b))
    (fun q => hb q q.property) (zero_le_one : (0:ℝ) ≤ 1) (show (0:ℝ) ≤ 5 by norm_num)
  refine LogTail.mono (he.rescale one_pos (show (0:ℝ) < 1/4 by norm_num)) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [one_mul]
  apply measureReal_mono _ (measure_ne_top μ _)
  rintro ω ⟨t,ht,x,hx,q,hq,hb'⟩
  refine ⟨t,ht,x,hx.trans ?_,⟨q,hq⟩,hb'⟩
  have ht0 := (rpow_pos_of_pos hT _).trans_le ht
  have h₁ := pow_le_pow_left₀ (rpow_nonneg hT.le _) ht 4
  rw [← rpow_mul_natCast hT.le,show (1:ℝ)/4 * (↑(4:ℕ) : ℝ) = 1 by norm_num,rpow_one] at h₁
  rw [one_mul,show (5:ℝ) = (↑(5:ℕ) : ℝ) by norm_num,rpow_natCast,pow_succ]
  exact mul_le_mul_of_nonneg_right h₁ ht0.le

end FiniteRange.Shared
