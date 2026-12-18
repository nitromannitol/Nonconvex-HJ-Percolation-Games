import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Games H5. Numerical scales. Compare three consecutive increments
with one earlier increment instead of using factorial asymptotics. -/
open Filter Real
namespace FiniteRange.Games

def contactFactor (i : ℕ) := 64*(i+1)*(i+2)
def contactAge (s : ℕ) : ℕ → ℕ
  | 0 => s
  | i+1 => contactFactor i * contactAge s i

variable {s i : ℕ}

theorem factor_lower (i : ℕ) : 4 ≤ contactFactor i := by
  unfold contactFactor
  nlinarith

theorem factor_mono : Monotone contactFactor := by
  intro i j hij
  unfold contactFactor
  gcongr

theorem factor_ratio (i : ℕ) : contactFactor (i+1) ≤ 4*contactFactor i := by
  unfold contactFactor
  nlinarith

theorem factor_three (i : ℕ) : contactFactor (3*i+2) ≤ (contactFactor i)^2 := by
  have hl : 9 ≤ contactFactor i := by unfold contactFactor; nlinarith
  apply le_trans _ (show 9*contactFactor i ≤ contactFactor i ^ 2 by nlinarith)
  unfold contactFactor
  nlinarith

theorem age_mono (s : ℕ) : Monotone (contactAge s) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [contactAge]
  exact Nat.le_mul_of_pos_left _ (by have := factor_lower i; omega)

theorem age_ge (s i : ℕ) : s ≤ contactAge s i := (age_mono s) (Nat.zero_le i)

theorem age_pos (hs : 0 < s) (i : ℕ) : 0 < contactAge s i := hs.trans_le (age_ge _ _)

theorem age_top (hs : 0 < s) : Tendsto (contactAge s) atTop atTop := by
  apply StrictMono.tendsto_atTop
  apply strictMono_nat_of_lt_succ
  intro i
  rw [contactAge]
  have h := Nat.mul_le_mul_right (contactAge s i) (factor_lower i)
  have hp := age_pos hs i
  omega

noncomputable def ageLog (s i : ℕ) := log (contactAge s i)

theorem log_four : 1 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith

theorem ageLog_succ (hs : 0 < s) (i : ℕ) :
    ageLog s (i+1) = log (contactFactor i) + ageLog s i := by
  have hh := age_pos hs i
  have hf : 0 < contactFactor i := by have := factor_lower i; omega
  unfold ageLog
  rw [contactAge,Nat.cast_mul,log_mul (by positivity) (by positivity)]

theorem ageLog_lower (hs : 4 ≤ s) (i : ℕ) : (i:ℝ)+1 ≤ ageLog s i := by
  induction i with
  | zero =>
    simpa only [ageLog,contactAge,Nat.cast_zero,zero_add] using
      log_four.trans (log_le_log (by norm_num) (show (4:ℝ) ≤ s by exact_mod_cast hs))
  | succ i ih =>
    rw [ageLog_succ (by omega),Nat.cast_succ]
    linarith [log_four.trans (log_le_log (by norm_num)
      (show (4:ℝ) ≤ contactFactor i by exact_mod_cast factor_lower i))]

theorem ageLog_three (hs : 4 ≤ s) (i : ℕ) : ageLog s (3*i) ≤ 6 * ageLog s i := by
  have hp : 0 < s := by omega
  induction i with
  | zero =>
    rw [Nat.mul_zero]
    linarith [ageLog_lower hs 0]
  | succ i ih =>
    have hb (j : ℕ) (hj : j ≤ 3*i+2) : log (contactFactor j) ≤ 2*log (contactFactor i) := by
      have hf : 0 < contactFactor j := by have := factor_lower j; omega
      have h := log_le_log (by positivity : 0 < (contactFactor j:ℝ))
        (show (contactFactor j:ℝ) ≤ (contactFactor i:ℝ)^2 by
          exact_mod_cast (factor_mono hj).trans (factor_three i))
      rwa [log_pow,Nat.cast_ofNat] at h
    rw [show 3*(i+1) = 3*i+2+1 by omega,ageLog_succ hp,ageLog_succ hp,ageLog_succ hp,
      ageLog_succ hp]
    linarith [hb (3*i+2) le_rfl,hb (3*i+1) (by omega),hb (3*i) (by omega)]

theorem ageLog_poly (hs : 4 ≤ s) :
    ∀ᶠ i : ℕ in atTop, ageLog s (3*i) ≤ (6*(log s+512)) * (i:ℝ)^3 := by
  have hh (i : ℕ) : ageLog s i ≤ log s + (i:ℝ)*contactFactor i := by
    induction i with
    | zero => simp [ageLog,contactAge]
    | succ i ih =>
      have hf : 0 < contactFactor i := by have := factor_lower i; omega
      rw [ageLog_succ (by omega),Nat.cast_succ]
      have h := Nat.cast_le (α := ℝ) |>.mpr (factor_mono (Nat.le_succ i))
      nlinarith [log_le_sub_one_of_pos (by positivity : 0 < (contactFactor i:ℝ))]
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hf : (contactFactor i:ℝ) ≤ 512*(i:ℝ)^2 := by
    unfold contactFactor
    push_cast
    nlinarith
  have hlog : 0 ≤ log s := log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
  linarith [ageLog_three hs i,hh i,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg i),
    mul_le_mul_of_nonneg_left (one_le_pow₀ hi' (n := 3)) hlog]

end FiniteRange.Games
