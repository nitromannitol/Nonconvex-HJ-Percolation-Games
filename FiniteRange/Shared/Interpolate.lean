import FiniteRange.Shared.ScaleErrors

/-! Recovering all sufficiently large real times from the sparse HJ contact scales. -/
open Filter Real
namespace FiniteRange.Shared

theorem scale_succ_square {s : ℝ} (hs : 1 ≤ s) {i : ℕ} (hi : 4 ≤ i) :
    hjScale s (i+1)^2 ≤ hjScale s i ^ 3 := by
  have hs0 := zero_lt_one.trans_le hs
  rw [← log_le_log_iff (pow_pos (scale_pos hs0 _) _) (pow_pos (scale_pos hs0 _) _),
    log_pow, log_pow, log_scale hs0, log_scale hs0]
  push_cast
  have hi' : (4:ℝ) ≤ i := by exact_mod_cast hi
  have h : 2 * ((i:ℝ)+1) * (i+1+11) ≤ 3 * i * ((i:ℝ)+11) := by nlinarith
  linarith only [log_nonneg hs, mul_le_mul_of_nonneg_right h (log_nonneg one_le_two)]

theorem scale_window {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    ∀ᶠ t : ℝ in atTop, ∃ i ≥ N, hjScale s i ^ 2 ≤ t ∧ t ≤ hjScale s i ^ 3 := by
  let k := max 4 N
  have ht := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    (scale_tendsto (zero_lt_one.trans_le hs))
  filter_upwards [eventually_ge_atTop (hjScale s k ^ 2)] with t h
  by_contra! hn
  have hle (n : ℕ) : hjScale s (k+n) ^ 2 ≤ t := by
    induction n with
    | zero => exact h
    | succ n ih =>
      have h4 : 4 ≤ k := le_max_left _ _
      have hN : N ≤ k := le_max_right _ _
      exact (scale_succ_square hs (i := k+n) (by omega)).trans
        (hn (k+n) (by omega) ih).le
  obtain ⟨m,hmt⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop t))
  exact (hmt (k+m) (by omega)).not_ge (hle m)

theorem of_scale_windows {s : ℝ} (hs : 1 ≤ s) {l : ℕ} {p : ℕ → ℝ} {f : ℝ → ℝ}
    (hp : Rapid atTop (fun i => log (hjScale s i)^l) p)
    (h : ∀ᶠ t : ℝ in atTop, ∀ i : ℕ, hjScale s i ^ 2 ≤ t → t ≤ hjScale s i ^ 3 → f t ≤ p i) :
    LogTail l f := by
  intro A hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp (A*3^l) (by positivity))
  filter_upwards [h, scale_window hs N, eventually_ge_atTop 1] with t ht hw ht1
  obtain ⟨i,hi,h₁,h₂⟩ := hw
  refine (ht i h₁ h₂).trans ((hN i hi).trans (exp_le_exp.mpr ?_))
  have hlog := log_le_log (zero_lt_one.trans_le ht1) h₂
  rw [log_pow] at hlog
  have hpow := pow_le_pow_left₀ (log_nonneg ht1) hlog l
  rw [mul_pow] at hpow
  push_cast at hpow
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left hpow hA.le]

theorem contact_tail {s : ℝ} (hs : 1 ≤ s) {l : ℕ} (hl : l ≠ 0)
    {p : ℕ → ℝ} {f : ℝ → ℝ} (hn : ∀ t, 0 ≤ f t)
    (hp : Rapid atTop (fun i => log (hjScale s i)^l) p)
    {C : ℝ} (hC : 0 < C) (k : ℕ)
    (h : ∀ᶠ t : ℝ in atTop, ∀ i : ℕ, hjScale s i ^ 2 ≤ t → t ≤ hjScale s i ^ 3 →
      f t ≤ C * t^k * p i) : LogTail l f := by
  let g := fun t => f t / (C * |t|^k)
  have hg : LogTail l g := by
    refine of_scale_windows hs hp ?_
    filter_upwards [h, eventually_gt_atTop 0] with t ht ht0 i hi hi'
    unfold g
    rw [abs_of_pos ht0, div_le_iff₀ (by positivity), mul_comm (p i)]
    exact ht i hi hi'
  have hg0 (t : ℝ) : 0 ≤ g t := div_nonneg (hn t) (by positivity)
  refine (hg.polynomial hl hg0 hC (Nat.cast_nonneg (α := ℝ) k)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold g
  rw [rpow_natCast, abs_of_pos ht, mul_div_cancel₀ _ (by positivity)]

end FiniteRange.Shared
