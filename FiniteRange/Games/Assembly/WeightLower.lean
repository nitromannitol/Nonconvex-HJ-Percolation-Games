import FiniteRange.Games.Assembly.WeakRate

/-! A lower bound uniform in every horizon with comparable logarithm,
including the inverse logarithmic class. -/
open Filter Real
namespace FiniteRange.Games.TailKind

theorem weight_lower {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, log t/3 ≤ log s →
      c * weight γ t ≤ weight γ s := by
  rcases hγ.eq_or_lt with h|h
  · refine ⟨1/2,by norm_num,?_⟩
    filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually
      (eventually_ge_atTop (2*log 3)),eventually_gt_atTop 1] with t ht ht' s hs
    have ht'' := log_pos ht'
    have hle := log_le_log (by positivity : 0 < log t/3) hs
    rw [log_div ht''.ne' (by norm_num)] at hle
    simp only [weight,h.symm,if_true]
    change 2*log 3 ≤ log (log t) at ht
    linarith only [ht,hle]
  refine ⟨(1/3:ℝ)^γ,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1] with t ht s hs
  have hp := log_pos ht
  simp only [weight,if_neg h.ne']
  rw [← mul_rpow (by norm_num) hp.le]
  exact rpow_le_rpow (by positivity) (by linarith only [hs]) h.le

end FiniteRange.Games.TailKind
