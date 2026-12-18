import FiniteRange.Shared.Iteration
import FiniteRange.Shared.LogTail

/-! Explicit scale arithmetic in HJ G3. -/
open Filter Real
namespace FiniteRange.Shared
noncomputable section
variable {s B : ℝ} {l : ℕ}

def hjScale (s : ℝ) : ℕ → ℝ
  | 0 => s
  | i+1 => (64 * 2^i) * hjScale s i

theorem scale_pos (hs : 0 < s) (i : ℕ) : 0 < hjScale s i := by
  induction i with
  | zero => exact hs
  | succ i ih => rw [hjScale]; positivity

theorem scale_strict (hs : 0 < s) : StrictMono (hjScale s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [hjScale]
  exact lt_mul_of_one_lt_left (scale_pos hs i) (by
    linarith [one_le_pow₀ (n := i) (one_le_two : (1:ℝ) ≤ 2)])

theorem log_scale (hs : 0 < s) (i : ℕ) :
    log (hjScale s i) = log s + i * ((i:ℝ)+11) / 2 * log 2 := by
  induction i with
  | zero => simp [hjScale]
  | succ i ih =>
    have h64 : log 64 = 6 * log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, log_pow]
      norm_num
    rw [hjScale,log_mul (by positivity) (scale_pos hs i).ne',
      log_mul (by norm_num) (by positivity), h64, log_pow, ih]
    push_cast
    ring

theorem scale_tendsto (hs : 0 < s) : Tendsto (hjScale s) atTop atTop := by
  have h : Tendsto (fun i : ℕ => (i:ℝ) * log 2) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (log_pos one_lt_two)).mpr tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _ (log s) h)
  filter_upwards with i
  calc
    log s + i*log 2 ≤ log (hjScale s i) := by
      rw [log_scale hs]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) (log_nonneg one_le_two)) _
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (scale_pos hs i)]

theorem scale_comparable (hs : 1 ≤ s) (i : ℕ) :
    log (hjScale s (3*i)) ≤ 9 * log (hjScale s i) := by
  simp only [log_scale (zero_lt_one.trans_le hs), Nat.cast_mul, Nat.cast_ofNat]
  linarith [log_nonneg hs, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (log_nonneg one_le_two)]

theorem scale_quadratic (hs : 1 ≤ s) :
    ∀ᶠ i : ℕ in atTop, log (hjScale s (3*i)) ≤ (log s + 21 * log 2) * (i:ℝ)^2 := by
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  rw [log_scale (zero_lt_one.trans_le hs)]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hi') (log_nonneg hs),
    mul_le_mul_of_nonneg_right (le_self_pow₀ hi' (by norm_num : 2 ≠ 0)) (log_nonneg one_le_two)]

theorem rapid_hj {p w : ℕ → ℝ} (hs : 1 ≤ s) (hB : 1 ≤ B)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i)
    (step : ∀ i, p (i+1) ≤ B^(i+1) * (p i ^ 2 + w i))
    (init : (2*B^2) * p 0 ≤ 1/2)
    (small : ∀ i, (2*B^(i+2))^2 * w i ≤ 1/2)
    (err : Rapid atTop (fun i => log (hjScale s i)^l) (fun i => (2*B^(i+2))^2 * w i)) :
    Rapid atTop (fun i => log (hjScale s i)^l) p := by
  have hs0 := zero_lt_one.trans_le hs
  have hs1 (i : ℕ) : 1 ≤ hjScale s i :=
    hs.trans ((scale_strict hs0).monotone (Nat.zero_le i))
  have hC : 0 < log s + 21 * log 2 := by linarith [log_nonneg hs, log_pos one_lt_two]
  refine rapid_split (a := fun i => 2*B^(i+2)) (b := fun i => B^(i+1)) hp hw
    (fun i => one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hB))
    (fun i => (hj_normalization B i).le) step init small ?_ ?_
    (pow_pos (by norm_num : (0:ℝ) < 9) l) (pow_pos hC l) (2*l) ?_ ?_ err
  · intro i j hij
    exact pow_le_pow_left₀ (log_nonneg (hs1 i))
      (log_le_log (scale_pos hs0 i) ((scale_strict hs0).monotone hij)) _
  · exact fun i => pow_nonneg (log_nonneg (hs1 i)) _
  · filter_upwards with i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (log_nonneg (hs1 _)) (scale_comparable hs i) _
  filter_upwards [scale_quadratic hs] with i hi
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (log_nonneg (hs1 _)) hi _

end
end FiniteRange.Shared
