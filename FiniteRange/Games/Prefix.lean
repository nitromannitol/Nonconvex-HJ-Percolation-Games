import FiniteRange.Games.Payoff
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! S1: geometric weighting of the prefix totals of any bounded sequence
of actual turn payments, including the discount rate one. -/

open Filter Topology
open scoped BigOperators

namespace FiniteRange.Games

noncomputable section

def prefixTotal (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, g k

@[simp] theorem prefixTotal_zero (g : ℕ → ℝ) : prefixTotal g 0 = 0 := by simp [prefixTotal]

theorem prefixTotal_succ (g : ℕ → ℝ) (n : ℕ) :
    prefixTotal g (n+1) = prefixTotal g n+g n := Finset.sum_range_succ _ _

theorem prefixTotal_bound (g : ℕ → ℝ) {M : ℝ} (h : ∀ k, |g k| ≤ M) (n : ℕ) :
    |prefixTotal g n| ≤ M*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixTotal_succ,Nat.cast_succ]
    have hb := (abs_add_le (prefixTotal g n) (g n)).trans (add_le_add ih (h n))
    linarith

/-- Finite summation by parts, with the remaining endpoint term written
explicitly. -/
theorem discount_prefix_finite (g : ℕ → ℝ) (rate : ℝ) (n : ℕ) :
    rate * (∑ k ∈ Finset.range n, (1-rate)^k*g k) =
      rate^2 * (∑ k ∈ Finset.range n, (1-rate)^k*prefixTotal g (k+1)) +
      rate*(1-rate)^n*prefixTotal g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,prefixTotal_succ,pow_succ (1-rate) n]
    nlinarith only [ih]

/-- Infinite identity (e:mixture) in the paper. Both sums are absolutely
convergent for a bounded sequence of payments. -/
theorem discount_prefix_identity (g : ℕ → ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (h : ∀ k, |g k| ≤ M) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) :
    rate * (∑' k : ℕ, (1-rate)^k*g k) =
      rate^2 * (∑' k : ℕ, (1-rate)^k*prefixTotal g (k+1)) := by
  let s := 1-rate
  have hs : 0 ≤ s := sub_nonneg.mpr hr'
  have hs' : s < 1 := by dsimp [s]; linarith
  have hnorm : ‖s‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hs]
  have hgeom : Summable (fun k : ℕ => s^k) := summable_geometric_of_lt_one hs hs'
  have hpoly : Summable (fun k : ℕ => (k:ℝ)*s^k) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hweighted : Summable (fun k : ℕ => s^k*g k) := by
    apply (hgeom.mul_right M).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs k)]
    exact mul_le_mul_of_nonneg_left (h k) (pow_nonneg hs k)
  have hbound : Summable (fun k : ℕ => M*((k:ℝ)+1)*s^k) := by
    have h' := (hpoly.add hgeom).mul_left M
    have he : (fun k : ℕ => M*((k:ℝ)+1)*s^k) = (fun k : ℕ => M*((k:ℝ)*s^k+s^k)) := by
      funext k
      ring
    rw [he]
    exact h'
  have hprefix : Summable (fun k : ℕ => s^k*prefixTotal g (k+1)) := by
    apply hbound.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs k)]
    have hh := mul_le_mul_of_nonneg_left (prefixTotal_bound g h (k+1)) (pow_nonneg hs k)
    push_cast at hh
    linarith only [hh]
  have htailBound (n : ℕ) : |rate*s^n*prefixTotal g n| ≤ rate*M*((n:ℝ)*s^n) := by
    simp only [abs_mul,abs_of_nonneg hr.le,abs_of_nonneg (pow_nonneg hs n)]
    have h' := mul_le_mul_of_nonneg_left (prefixTotal_bound g h n) (mul_nonneg hr.le (pow_nonneg hs n))
    linarith only [h']
  have htail : Tendsto (fun n : ℕ => rate*s^n*prefixTotal g n) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => rate*M*((n:ℝ)*s^n)) atTop (𝓝 0) := by
      simpa using hpoly.tendsto_atTop_zero.const_mul (rate*M)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn
    simpa only [Real.dist_eq,sub_zero] using (htailBound n).trans_lt hn
  have hleft : Tendsto (fun n : ℕ => rate * (∑ k ∈ Finset.range n, s^k*g k)) atTop
      (𝓝 (rate * ∑' k : ℕ, s^k*g k)) := hweighted.hasSum.tendsto_sum_nat.const_mul rate
  have hright : Tendsto (fun n : ℕ => rate^2*(∑ k ∈ Finset.range n, s^k*prefixTotal g (k+1)) +
      rate*s^n*prefixTotal g n) atTop (𝓝 (rate^2*∑' k : ℕ, s^k*prefixTotal g (k+1))) := by
    simpa only [add_zero] using (hprefix.hasSum.tendsto_sum_nat.const_mul (rate^2)).add htail
  exact tendsto_nhds_unique hleft (hright.congr (fun n => (discount_prefix_finite g rate n).symm))

end
end FiniteRange.Games
