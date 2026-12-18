import FiniteRange.Shared.Scales

/-! Initial smallness and absorption of the exponentially growing HJ cover
constants at all contact scales. -/
open Filter Real
namespace FiniteRange.Shared
noncomputable section
variable {s B : ℝ} {l : ℕ}

def loss (B : ℝ) := (2 * log 2 + 4 * log B) / log 2

theorem loss_pos (hB : 1 ≤ B) : 0 < loss B := by
  have h := log_pos one_lt_two
  exact div_pos (by linarith [log_nonneg hB]) h

private theorem scale_log_lower (hs : exp 1 ≤ s) (i : ℕ) :
    ((i : ℝ)+1) * log 2 ≤ log (hjScale s i) := by
  have h2 : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hs0 : 0 < s := (exp_pos _).trans_le hs
  rw [log_scale hs0]
  have hi : (i : ℝ) ≤ i * ((i:ℝ)+11) / 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  linarith [log_le_log zero_lt_two (h2.trans hs),
    mul_le_mul_of_nonneg_right hi (log_nonneg one_le_two)]

theorem loss_bound (hs : exp 1 ≤ s) (hB : 1 ≤ B) (hl : l ≠ 0) (i : ℕ) :
    (2 * B^(i+2))^2 ≤ exp (loss B * log (hjScale s i)^l) := by
  have hB0 := zero_lt_one.trans_le hB
  have hs0 : 0 < s := (exp_pos _).trans_le hs
  have hi : exp 1 ≤ hjScale s i := hs.trans ((scale_strict hs0).monotone (Nat.zero_le i))
  have he : 1 ≤ log (hjScale s i) := (le_log_iff_exp_le (scale_pos hs0 i)).mpr hi
  have hd := (scale_log_lower hs i).trans (le_self_pow₀ he hl)
  rw [← log_le_iff_le_exp (by positivity), log_pow, log_mul (by norm_num) (by positivity), log_pow]
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (loss_pos hB).le)
  have hlog : log 2 ≠ 0 := (log_pos one_lt_two).ne'
  rw [loss, div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hlog]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (log_nonneg hB),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (log_nonneg one_le_two)]

theorem rapid_normalized_error (hs : exp 1 ≤ s) (hB : 1 ≤ B) (hl : l ≠ 0)
    {w : ℝ → ℝ} (hw : LogTail l w) (hn : ∀ t, 0 ≤ w t) :
    Rapid atTop (fun i => log (hjScale s i)^l)
      (fun i => (2*B^(i+2))^2 * w (hjScale s i)) := by
  have ht := scale_tendsto ((exp_pos 1).trans_le hs)
  apply Rapid.absorb (f := fun i => w (hjScale s i)) _ (loss_pos hB).le
  · exact Eventually.of_forall fun i =>
      mul_le_mul_of_nonneg_right (loss_bound hs hB hl i) (hn _)
  exact fun A hA => ht.eventually (hw A hA)

/-- The onset depends on the error law, as required in G9. -/
theorem uniform_initial_error (hB : 1 ≤ B) (hl : l ≠ 0)
    {w : ℝ → ℝ} (hw : LogTail l w) (hn : ∀ t, 0 ≤ w t) :
    ∀ᶠ s : ℝ in atTop, ∀ i : ℕ, (2*B^(i+2))^2 * w (hjScale s i) ≤ 1/2 := by
  have hr : LogTail l (fun t => exp (loss B * log t ^ l) * w t) :=
    Rapid.absorb hw (loss_pos hB).le (Eventually.of_forall fun _ => le_rfl)
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp
    (Rapid.vanish hr (logPower_tendsto hl) (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop (exp 1)] with s h hs i
  have hs0 := (exp_pos 1).trans_le hs
  have ht : t₀ ≤ hjScale s i := h.trans ((scale_strict hs0).monotone (Nat.zero_le i))
  exact (mul_le_mul_of_nonneg_right (loss_bound hs hB hl i) (hn _)).trans (ht₀ _ ht).le

theorem hj_contact_decay (hB : 1 ≤ B) (hl : l ≠ 0)
    {w : ℝ → ℝ} (hw : LogTail l w) (hn : ∀ t, 0 ≤ w t) :
    ∀ᶠ s : ℝ in atTop, ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) →
      (2*B^2)*p 0 ≤ 1/2 →
      (∀ i, p (i+1) ≤ B^(i+1) * (p i ^ 2 + w (hjScale s i))) →
      Rapid atTop (fun i => log (hjScale s i)^l) p := by
  filter_upwards [uniform_initial_error hB hl hw hn, eventually_ge_atTop (exp 1)]
    with s he hs p hp hi h
  exact rapid_hj (by linarith [add_one_le_exp 1]) hB hp (fun _ => hn _) h hi he
    (rapid_normalized_error hs hB hl hw hn)

end
end FiniteRange.Shared
