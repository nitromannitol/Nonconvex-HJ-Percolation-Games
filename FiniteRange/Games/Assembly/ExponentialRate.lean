import FiniteRange.Shared.GameRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The fixed-tolerance exponential estimates and the fair-coin
stretched exponential error belong to every strong class. -/
open Real Filter
namespace FiniteRange.Games
open FiniteRange.Shared

theorem stretched_strong {ι : Type*} {F : Filter ι} {T f : ι → ℝ}
    (ht : Tendsto T F atTop) (i : ℕ) {C c β : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hβ : 0 < β) (h : ∀ᶠ x in F, f x ≤ C * exp (-c * T x ^ β)) :
    (TailKind.strong i).small F T f := by
  rw [TailKind.strong_iff]
  intro A hA
  have hpow := (isLittleO_log_rpow_rpow_atTop ((i+1:ℕ):ℝ) hβ).bound
    (show 0 < c/(2*A) by positivity)
  filter_upwards [ht.eventually hpow, h, ht.eventually (eventually_gt_atTop 1),
    (tendsto_rpow_atTop hβ |>.comp ht).eventually (eventually_ge_atTop (2*log C/c))]
    with x hx hf hx' hlog
  change 2*log C/c ≤ T x ^ β at hlog
  have hp := zero_lt_one.trans hx'
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg (log_nonneg hx'.le) _),
    norm_of_nonneg (rpow_nonneg hp.le _)] at hx
  rw [div_mul_eq_mul_div] at hx
  apply hf.trans
  rw [← log_le_iff_le_exp (mul_pos hC (exp_pos _)),log_mul hC.ne' (exp_pos _).ne',log_exp]
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*A)).mp hx, (div_le_iff₀ hc).mp hlog]

theorem exponential_strong {f : ℕ → ℝ} (i : ℕ) {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, f n ≤ C * exp (-c * n)) :
    (TailKind.strong i).small atTop Nat.cast f := by
  apply stretched_strong tendsto_natCast_atTop_atTop i hC hc one_pos
  simpa only [rpow_one] using h

end FiniteRange.Games
