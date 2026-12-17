import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic contact estimates for HJ G2–G3 and Games H5. -/
namespace FiniteRange.Shared

/-- The coefficient condition covers both the exponential and the polynomial covers. -/
theorem normalize_contact {a b c p q w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hcoeff : 2 * b * c ≤ a ^ 2) (hstep : q ≤ c * (p ^ 2 + w)) :
    b * q ≤ max ((a * p) ^ 2) (a ^ 2 * w) := by
  calc
    b * q ≤ b * (c * (p ^ 2 + w)) := mul_le_mul_of_nonneg_left hstep hb
    _ ≤ ((a * p) ^ 2 + a ^ 2 * w) / 2 := by
      linarith only [mul_le_mul_of_nonneg_right hcoeff (add_nonneg (sq_nonneg p) hw)]
    _ ≤ _ := by
      linarith only [le_max_left ((a * p) ^ 2) (a ^ 2 * w),
        le_max_right ((a * p) ^ 2) (a ^ 2 * w)]

theorem contact_invariant {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (step : ∀ i, x (i+1) ≤ max (x i ^ 2) (y i))
    (init : x 0 ≤ 1/2) (small : ∀ i, y i ≤ 1/2) (i : ℕ) : x i ≤ 1/2 := by
  induction i with
  | zero => exact init
  | succ i ih =>
    exact (step i).trans (max_le (by nlinarith [hx i]) (small i))

/-- Start the iteration at any intermediate scale. Only errors in this window matter. -/
theorem contact_window {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i)
    (step : ∀ i, x (i+1) ≤ max (x i ^ 2) (y i))
    (j n : ℕ) (init : x j ≤ 1/2) {e : ℝ} (he : e ≤ 1)
    (err : ∀ k, j ≤ k → k < j+n → y k ≤ e) :
    x (j+n) ≤ max ((1/2 : ℝ) ^ (2^n : ℕ)) e := by
  induction n with
  | zero => simpa using init.trans (le_max_left (1/2 : ℝ) e)
  | succ n ih =>
    have h := ih (fun k hk hkn => err k hk (Nat.lt_succ_of_lt hkn))
    refine (step (j+n)).trans (max_le ?_ ((err _ (Nat.le_add_right j n)
      (Nat.lt_succ_self _)).trans (le_max_right _ _)))
    rw [pow_succ (2 : ℕ), pow_mul]
    rcases le_max_iff.mp h with h | h
    · exact le_max_of_le_left (pow_le_pow_left₀ (hx _) h 2)
    · exact le_max_of_le_right (by nlinarith [hx (j+n)])

/-- HJ cover constant at the next step, with normalization 2 B^(i+2). -/
theorem hj_normalization (B : ℝ) (i : ℕ) :
    2 * (2 * B ^ (i+3)) * B ^ (i+1) = (2 * B ^ (i+2)) ^ 2 := by
  ring

/-- Games normalization with a fixed upper bound on the quotient of successive covers. -/
theorem games_normalization {B B' C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hratio : B' ≤ C * B) :
    2 * (2 * C * B') * B ≤ (2 * C * B) ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_left hratio (mul_nonneg hC hB)]

end FiniteRange.Shared
