import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! O1: convergence of the mean total when its concatenation errors are
sublinear with a fixed power saving. The paper's sqrt(n log n) estimate
implies such a saving. The proof is the dyadic argument of O1. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

def meanRate (a : ℕ → ℝ) (n : ℕ) : ℝ := a n/n

/-- Concatenating a fixed number of equal-length pieces costs an error at
most the number of pieces times the bound at the full length. -/
theorem almostAdditive_repeat (a : ℕ → ℝ) {C β : ℝ} (hC : 0 ≤ C)
    (hβ : β ≤ 1)
    (hadd : ∀ n m : ℕ, 0 < n → 0 < m →
      |a (n+m)-a n-a m| ≤ C*((n+m:ℕ):ℝ)^(1-β))
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    |a (n*t)-(n:ℝ)*a t| ≤ (n:ℝ)*C*((n*t:ℕ):ℝ)^(1-β) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n=0
    · subst n
      simp
      positivity
    have hn₀ : 0 < n := Nat.pos_of_ne_zero hn'
    have hnt : 0 < n*t := Nat.mul_pos hn₀ ht
    have hnt' : (0:ℝ) < (n*t:ℕ) := by exact_mod_cast hnt
    rw [Nat.succ_mul,Nat.cast_succ]
    have hstep := hadd (n*t) t hnt ht
    have hmon : ((n*t:ℕ):ℝ)^(1-β) ≤ ((n*t+t:ℕ):ℝ)^(1-β) :=
      Real.rpow_le_rpow hnt'.le (by exact_mod_cast Nat.le_add_right (n*t) t) (by linarith)
    have hi := (ih hn₀).trans (mul_le_mul_of_nonneg_left hmon (by positivity))
    calc
      _ = |(a (n*t+t)-a (n*t)-a t)+(a (n*t)-n*a t)| := by congr 1; ring
      _ ≤ |a (n*t+t)-a (n*t)-a t|+|a (n*t)-n*a t| := abs_add_le _ _
      _ ≤ C*((n*t+t:ℕ):ℝ)^(1-β) + n*C*((n*t+t:ℕ):ℝ)^(1-β) :=
        add_le_add hstep hi
      _ = _ := by ring

/-- Normalize the repeat error by the total length. -/
theorem almostAdditive_repeat_rate (a : ℕ → ℝ) {C β : ℝ} (hC : 0 ≤ C)
    (hβ : β ≤ 1)
    (hadd : ∀ n m : ℕ, 0 < n → 0 < m →
      |a (n+m)-a n-a m| ≤ C*((n+m:ℕ):ℝ)^(1-β))
    {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    |meanRate a (n*t)-meanRate a t| ≤ (n:ℝ)*C*((n*t:ℕ):ℝ)^(-β) := by
  have hnt : (0:ℝ) < (n*t:ℕ) := by exact_mod_cast Nat.mul_pos hn ht
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold meanRate
  rw [show a (n*t)/((n*t:ℕ):ℝ)-a t/(t:ℝ) =
    (a (n*t)-n*a t)/((n*t:ℕ):ℝ) by push_cast; field_simp,
    abs_div,abs_of_pos hnt]
  calc
    _ ≤ n*C*((n*t:ℕ):ℝ)^(1-β)/((n*t:ℕ):ℝ) :=
      div_le_div_of_nonneg_right (almostAdditive_repeat a hC hβ hadd hn ht) hnt.le
    _ = _ := by
      have hp := Real.rpow_sub hnt (1-β) 1
      rw [Real.rpow_one] at hp
      rw [mul_div_assoc,← hp,show 1-β-1 = -β by ring]

/-- Dyadic evolution of the normalized mean. -/
theorem dyadic_rate_step (a : ℕ → ℝ) {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β)
    (hadd : ∀ n m : ℕ, 0 < n → 0 < m →
      |a (n+m)-a n-a m| ≤ C*((n+m:ℕ):ℝ)^(1-β))
    {n : ℕ} (hn : 0 < n) (j : ℕ) :
    dist (meanRate a (2^j*n)) (meanRate a (2^(j+1)*n)) ≤
      (C*(n:ℝ)^(-β))*((2:ℝ)^(-β))^j := by
  let k := 2^j*n
  have hk : 0 < k := Nat.mul_pos (by positivity) hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hkk : (0:ℝ) < (k+k:ℕ) := by exact_mod_cast Nat.add_pos_left hk k
  have hnext : 2^(j+1)*n = k+k := by dsimp [k]; rw [pow_succ]; ring
  rw [hnext,Real.dist_eq,abs_sub_comm]
  change |meanRate a (k+k)-meanRate a k| ≤ _
  unfold meanRate
  rw [show a (k+k)/((k+k:ℕ):ℝ)-a k/(k:ℝ) =
    (a (k+k)-a k-a k)/((k+k:ℕ):ℝ) by push_cast; field_simp; ring,
    abs_div,abs_of_pos hkk]
  calc
    _ ≤ C*((k+k:ℕ):ℝ)^(1-β)/((k+k:ℕ):ℝ) :=
      div_le_div_of_nonneg_right (hadd k k hk hk) hkk.le
    _ = C*((k+k:ℕ):ℝ)^(-β) := by
      have hp := Real.rpow_sub hkk (1-β) 1
      rw [Real.rpow_one] at hp
      rw [mul_div_assoc,← hp,show 1-β-1 = -β by ring]
    _ ≤ C*(k:ℝ)^(-β) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hk'
        (by exact_mod_cast Nat.le_add_right k k) (by linarith)) hC
    _ = _ := by
      dsimp [k]
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by positivity : 0 ≤ (2:ℝ)),
        mul_comm (j:ℝ) (-β),Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast]
      ring

/-- The dyadic limits are independent of the initial length. The common
limit then approximates every normalized mean by a power-decaying error. -/
theorem almostAdditive_mean_limit (a : ℕ → ℝ) {C β : ℝ} (hC : 0 ≤ C)
    (hβ : 0 < β) (hβ' : β ≤ 1)
    (hadd : ∀ n m : ℕ, 0 < n → 0 < m →
      |a (n+m)-a n-a m| ≤ C*((n+m:ℕ):ℝ)^(1-β)) :
    ∃ h : ℝ, Tendsto (meanRate a) atTop (𝓝 h) ∧
      ∀ n : ℕ, 0 < n → |meanRate a n-h| ≤
        C*(n:ℝ)^(-β)/(1-(2:ℝ)^(-β)) := by
  let r := (2:ℝ)^(-β)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hdyad (n : ℕ) (hn : 0 < n) :
      ∃ h : ℝ, Tendsto (fun j : ℕ => meanRate a (2^j*n)) atTop (𝓝 h) ∧
        |meanRate a n-h| ≤ C*(n:ℝ)^(-β)/(1-r) := by
    have hstep := dyadic_rate_step a hC hβ hadd hn
    obtain ⟨h,hlim⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric r (C*(n:ℝ)^(-β)) hr hstep)
    refine ⟨h,hlim,?_⟩
    simpa only [pow_zero,one_mul,Real.dist_eq] using
      dist_le_of_le_geometric_of_tendsto₀ r (C*(n:ℝ)^(-β)) hr hstep hlim
  obtain ⟨h,hbase,_⟩ := hdyad 1 zero_lt_one
  have hclose (n : ℕ) (hn : 0 < n) :
      |meanRate a n-h| ≤ C*(n:ℝ)^(-β)/(1-r) := by
    obtain ⟨g,hlim,hclose⟩ := hdyad n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hpow : Tendsto (fun j : ℕ => (2:ℝ)^j) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have htend : Tendsto (fun j : ℕ => ((n*2^j:ℕ):ℝ)) atTop atTop := by
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      exact (tendsto_const_mul_atTop_of_pos hn').2 hpow
    have hupper : Tendsto (fun j : ℕ => (n:ℝ)*C*((n*2^j:ℕ):ℝ)^(-β)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hβ).comp htend).const_mul ((n:ℝ)*C)
    have hdiff : Tendsto (fun j : ℕ => |meanRate a (2^j*n)-meanRate a (2^j)|) atTop
        (𝓝 |g-h|) := (hlim.sub (by simpa only [mul_one] using hbase)).abs
    have hb (j : ℕ) : |meanRate a (2^j*n)-meanRate a (2^j)| ≤
        (n:ℝ)*C*((n*2^j:ℕ):ℝ)^(-β) := by
      rw [Nat.mul_comm (2^j) n]
      exact almostAdditive_repeat_rate a hC hβ' hadd hn (by positivity)
    have hzero := le_of_tendsto_of_tendsto' hdiff hupper hb
    have heq : g = h := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
    simpa [heq] using hclose
  refine ⟨h,?_,hclose⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => C*(n:ℝ)^(-β)/(1-r)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hβ).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).const_mul C).div_const (1-r)
  filter_upwards [(tendsto_order.mp ht).2 ε hε,eventually_gt_atTop 0] with n hn hn'
  rw [Real.dist_eq]
  exact (hclose n hn').trans_lt hn

end
end FiniteRange.Games
