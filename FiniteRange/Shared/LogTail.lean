import FiniteRange.Shared.Rapid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-! Closure of the strong classes under time changes, polynomial losses and
summing later dyadic scales (HJ A0, Games H2). -/
open Real Filter
namespace FiniteRange.Shared

variable {l : ℕ} {f : ℝ → ℝ}

theorem LogTail.rescale (hf : LogTail l f) {c β : ℝ} (hc : 0 < c) (hb : 0 < β) :
    LogTail l (fun t => f (c * t ^ β)) := by
  have ht := (tendsto_const_mul_atTop_of_pos hc).mpr (tendsto_rpow_atTop hb)
  refine Rapid.change_time hf ht (c := (β/2)^l) (by positivity) ?_
  filter_upwards [eventually_gt_atTop 1,
    tendsto_log_atTop.eventually (eventually_ge_atTop (-log c / (β/2)))] with t ht1 ht2
  have htp : 0 < t := zero_lt_one.trans ht1
  rw [log_mul hc.ne' (rpow_pos_of_pos htp β).ne', log_rpow htp, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (log_nonneg ht1.le))
    (by linarith [(div_le_iff₀ (show 0 < β/2 by positivity)).mp ht2]) _

theorem LogTail.polynomial (hl : l ≠ 0) (hf : LogTail l f) (hn : ∀ t, 0 ≤ f t)
    {C b : ℝ} (hC : 0 < C) (hb : 0 ≤ b) :
    LogTail l (fun t => C * t ^ b * f t) := by
  refine Rapid.absorb hf (C := b+1) (by linarith) ?_
  filter_upwards [eventually_gt_atTop 0, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (logPower_tendsto hl).eventually (eventually_ge_atTop (log C))] with t ht ht1 ht2
  refine mul_le_mul_of_nonneg_right ?_ (hn _)
  rw [← log_le_iff_le_exp (mul_pos hC (rpow_pos_of_pos ht b)),
    log_mul hC.ne' (rpow_pos_of_pos ht b).ne', log_rpow ht]
  linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ ht1 hl) hb]

private theorem pow_increment {x y : ℝ} (hx : 1 ≤ x) (hy : 0 ≤ y) (hl : l ≠ 0) :
    x ^ l + y ≤ (x+y) ^ l := by
  cases l with
  | zero => contradiction
  | succ n =>
    rw [pow_succ, pow_succ]
    have hn : 1 ≤ x ^ n := one_le_pow₀ hx
    calc
      _ ≤ x ^ n * (x+y) := by linarith [mul_le_mul_of_nonneg_right hn hy]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_le_one.trans hx) (le_add_of_nonneg_right hy) _)
        (by linarith)

theorem LogTail.dyadic_estimate (hl : l ≠ 0) (hf : LogTail l f)
    (A : ℝ) (hA : 0 < A) :
    ∀ᶠ t : ℝ in atTop, ∀ i : ℕ,
      f (2^i * t) ≤ (1/2 : ℝ)^i * exp (-(A+1) * log t ^ l) := by
  obtain ⟨t₀,h₀⟩ := eventually_atTop.1 (hf (A+1) (by linarith))
  filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with t ht₀ ht ht1 i
  have hi : 0 ≤ (i : ℝ) * log 2 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two)
  have hp := pow_increment ht1 hi hl
  refine (h₀ (2^i*t) (ht₀.trans (le_mul_of_one_le_left ht.le (one_le_pow₀ one_le_two)))).trans ?_
  dsimp only
  rw [log_mul (show (2 : ℝ) ^ i ≠ 0 by positivity) ht.ne', log_pow, add_comm ((i : ℝ) * log 2)]
  have hhalf : (1/2 : ℝ) = exp (-log 2) := by
    rw [exp_neg,exp_log (by norm_num),one_div]
  rw [hhalf, ← exp_nat_mul, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ A+1 by linarith), mul_nonneg hA.le hi]

theorem LogTail.dyadic (hl : l ≠ 0) (hf : LogTail l f) (hn : ∀ t, 0 ≤ f t) :
    LogTail l (fun t => ∑' i : ℕ, f (2^i * t)) := by
  intro A hA
  filter_upwards [hf.dyadic_estimate hl A hA,
    (logPower_tendsto hl).eventually (eventually_ge_atTop 1)] with t ht ht1
  have hg := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (exp (-(A+1) * log t ^ l))
  have hs := Summable.of_nonneg_of_le (fun i => hn (2^i*t)) ht hg.summable
  refine (hs.tsum_le_tsum ht hg.summable).trans (hg.tsum_eq.le.trans ?_)
  have he : (1 - 1/2 : ℝ)⁻¹ ≤ exp (log t ^ l) := by
    norm_num
    linarith [add_one_le_exp (log t ^ l)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith

end FiniteRange.Shared
