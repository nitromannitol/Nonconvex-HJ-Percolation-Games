import FiniteRange.Games.Dimension
import FiniteRange.Shared.Escaping
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Explicit scales and simultaneous error bound in Games C5. -/
open Filter Real
namespace FiniteRange.Games.Counterexample

def evenScale (l n : ℕ) := 2*(n/(2*l))

theorem evenScale_bounds {l : ℕ} (hl : 0 < l) (n : ℕ) :
    l*evenScale l n ≤ n ∧ n < l*evenScale l n + 2*l := by
  have hh := Nat.mod_add_div n (2*l)
  have hm := Nat.mod_lt n (show 0 < 2*l by omega)
  rw [show l*evenScale l n = 2*l*(n/(2*l)) by unfold evenScale; ring]
  omega

theorem evenScale_tendsto {l : ℕ} (hl : 0 < l) :
    Tendsto (evenScale l) atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop (l*m+2*l)] with n hn
  have h := (evenScale_bounds hl n).2
  exact le_of_not_gt fun he => by linarith [Nat.mul_le_mul_left l he.le]

theorem evenScale_trials {l : ℕ} (hl : 2 < l) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, H < evenScale l n ∧ 0 < n ∧
      l * (2*evenScale l n+H) ≤ 3*n ∧
      (l-1)*n ≤ l^2*evenScale l n-H ∧ n ≤ l^2*evenScale l n-H := by
  have hl' : 0 < l := by omega
  filter_upwards [(evenScale_tendsto hl').eventually (eventually_gt_atTop H),
    eventually_ge_atTop (2*l^2 + H),eventually_ge_atTop (l*H),
    eventually_gt_atTop 0] with n hm hn hh hn0
  obtain ⟨h₁,h₂⟩ := evenScale_bounds hl' n
  have h₃ : (l-1)*n+H ≤ l^2*evenScale l n := by
    rw [Nat.sub_mul,one_mul]
    have h₄ : n ≤ l*n := Nat.le_mul_of_pos_left n hl'
    have h₅ := Nat.sub_add_cancel h₄
    linarith only [h₅,Nat.mul_le_mul_left l h₂.le,hn]
  refine ⟨hm,hn0,by linarith,by omega,?_⟩
  exact (Nat.le_mul_of_pos_left n (show 0 < l-1 by omega)).trans (by omega)

theorem discount_remainder {l n b : ℕ} (hl : 2 < l) (hn : 0 < n) (hb : (l-1)*n ≤ b) :
    (1-1/(n:ℝ))^b ≤ 1/(l:ℝ) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hl' : (2:ℝ) < l := by exact_mod_cast hl
  have h₁ : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
  have h₂ : ((l:ℝ)-1)*n ≤ b := by
    have h : ((↑(l-1) : ℝ))*n ≤ b := by exact_mod_cast hb
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at h
  calc
    _ ≤ (exp (-(1/(n:ℝ))))^b :=
      pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(1/(n:ℝ)))]) _
    _ ≤ exp (-((l:ℝ)-1)) := by
      rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_le_neg_iff,← mul_div_assoc,mul_one,
        le_div_iff₀ hn0]
      exact h₂
    _ ≤ _ := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp ((l:ℝ)-1)])

theorem search_fraction {l n t : ℕ} (hl : 2 < l) (hn : 0 < n) (ht : l*t ≤ 3*n) :
    (t:ℝ)/n ≤ 3/(l:ℝ) := by
  have hl' : (2:ℝ) < l := by exact_mod_cast hl
  rw [div_le_div_iff₀ (by positivity) (by linarith),mul_comm (t:ℝ)]
  exact_mod_cast ht

theorem discount_search {l n t b : ℕ} (hl : 2 < l) (hn : 0 < n) (ht : l*t ≤ 3*n)
    (hb : (l-1)*n ≤ b) :
    1-4/(l:ℝ) ≤ (1-1/(n:ℝ))^t * (1-(1-1/(n:ℝ))^b) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : 1/(n:ℝ) ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
  have h₂ := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(1/(n:ℝ))) t
  rw [← sub_eq_add_neg,mul_neg,← mul_div_assoc,mul_one] at h₂
  have h₃ : 0 ≤ 1-1/(n:ℝ) := by linarith
  have h₄ := pow_le_one₀ h₃ (by linarith [show (0:ℝ) ≤ 1/n by positivity]) (n := t)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (pow_nonneg h₃ b)
  linarith only [h₂,h₅,search_fraction hl hn ht,discount_remainder hl hn hb,
    show (4:ℝ)/l = 3/l + 1/l by ring]

end FiniteRange.Games.Counterexample
