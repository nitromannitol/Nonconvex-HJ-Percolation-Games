import FiniteRange.Shared.Annulus

/-! Scale comparisons at the positive maximum in HJ G5–G6. -/
open Filter Real
namespace FiniteRange.HJ

variable {d : ℕ} {C η J M τ δ : ℝ}

theorem contact_radius (hC : 1 ≤ C) (hη : 0 < η) (hJ : 1 ≤ J) :
    ∀ᶠ T : ℝ in atTop, ∀ r ≤ T^((3:ℝ)/4), J*r < η*T/C := by
  have hc := zero_lt_one.trans_le hC
  filter_upwards [eventually_gt_atTop 0,(tendsto_rpow_atTop (by norm_num :
    (0:ℝ) < 1/4)).eventually (eventually_gt_atTop (J*C/η))] with T hT ht r hr
  rw [lt_div_iff₀ hc]
  have he := mul_lt_mul_of_pos_right ((div_lt_iff₀ hη).mp ht)
    (rpow_pos_of_pos hT ((3:ℝ)/4))
  have heq : T^((1:ℝ)/4) * T^((3:ℝ)/4) = T := by
    rw [← rpow_add hT,show (1:ℝ)/4 + 3/4 = 1 by norm_num,rpow_one]
  linarith only [he,congrArg (fun x => x*η) heq,
    mul_le_mul_of_nonneg_left hr (mul_pos (zero_lt_one.trans_le hJ) hc).le]

theorem peak_scale (hC : 1 ≤ C) (hτ : 0 < τ) (hδ : 0 < δ) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ r ≥ T^((1:ℝ)/2), ∀ x y : Space d, ‖y‖ ≤ M*T →
      δ*r ≤ C*‖x-y‖ → T^((1:ℝ)/4) ≤ τ*‖x-y‖ ∧ ‖x‖ ≤ T*(τ*‖x-y‖) := by
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (C/(τ*δ))),
    ht.eventually (eventually_ge_atTop (2*M)),eventually_ge_atTop (2/τ)]
    with T hT hc hm ht' r hr x y hy hx
  have h₁ := (div_le_iff₀ (mul_pos hτ hδ)).mp hc
  have h₂ : T^((1:ℝ)/4) * T^((1:ℝ)/4) ≤ r := by
    rw [← rpow_add hT,show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
    exact hr
  have h₃ : T^((1:ℝ)/4) ≤ τ*‖x-y‖ := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hC)
    linarith only [mul_le_mul_of_nonneg_right h₁ (rpow_pos_of_pos hT ((1:ℝ)/4)).le,
      mul_le_mul_of_nonneg_left h₂ (mul_pos hτ hδ).le,mul_le_mul_of_nonneg_left hx hτ.le]
  refine ⟨h₃,?_⟩
  have h₄ := norm_add_le (x-y) y
  rw [sub_add_cancel] at h₄
  linarith only [h₄,hy,mul_le_mul_of_nonneg_left (hm.trans h₃) hT.le,
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hτ).mp ht') (norm_nonneg (x-y))]

end FiniteRange.HJ
