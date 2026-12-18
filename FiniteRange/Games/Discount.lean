import FiniteRange.Games.Comparison
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

/-! ## S1: infinite normalized discount, uniform truncation and comparison -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- Omitting all payments after n turns costs at most the tail mass
times the absolute reward bound, uniformly in the further truncation. -/
theorem discountTrunc_tail (rule : Rule) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n m : ℕ) (x : X) :
    |G.discountTrunc rule rate (n+m) x - G.discountTrunc rule rate n x| ≤
      (1-rate)^n * M := by
  unfold discountTrunc
  rw [G.evaluation_add rule rate (1-rate) n m, G.evaluation_iterate rule rate (1-rate) n]
  apply G.iterate_abs_sub_le rule rate (1-rate) (sub_nonneg.mpr hr')
  intro y
  rw [sub_zero]
  calc
    _ ≤ M * (1 - (1-rate)^m) := G.discountTrunc_bound rule hr hr' hpay m y
    _ ≤ M := by
      have hp := pow_nonneg (sub_nonneg.mpr hr') m
      nlinarith [mul_nonneg hM hp]

theorem discountTrunc_cauchy (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    CauchySeq (fun n => G.discountTrunc rule rate n x) := by
  have ht : Tendsto (fun n : ℕ => (1-rate)^n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr')
      (by linarith : 1-rate < 1)).mul_const M
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hsmall := (tendsto_order.mp ht).2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N, fun n hn m hm => ?_⟩
  rcases le_total n m with hnm | hmn
  · rw [Real.dist_eq, abs_sub_comm, ← Nat.add_sub_of_le hnm]
    exact lt_of_le_of_lt (G.discountTrunc_tail rule hr.le hr' hM hpay n (m-n) x) (hN n hn)
  · rw [Real.dist_eq, ← Nat.add_sub_of_le hmn]
    exact lt_of_le_of_lt (G.discountTrunc_tail rule hr.le hr' hM hpay m (n-m) x) (hN m hm)

/-- Normalized value of the infinite discounted game, defined as the limit
of its actual finite truncations. The existence proof uses bounded rewards
and a positive rate at most one. -/
def discountValue (rule : Rule) (rate : ℝ) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ => G.discountTrunc rule rate n x)

theorem discount_tendsto (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    Tendsto (fun n => G.discountTrunc rule rate n x) atTop
      (𝓝 (G.discountValue rule rate x)) := by
  unfold discountValue
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (G.discountTrunc_cauchy rule hr hr' hM hpay x))

theorem discountValue_tail (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n : ℕ) (x : X) :
    |G.discountValue rule rate x - G.discountTrunc rule rate n x| ≤ (1-rate)^n * M := by
  apply le_of_tendsto ((G.discount_tendsto rule hr hr' hM hpay x).sub_const
    (G.discountTrunc rule rate n x)).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.add_sub_of_le hm]
  exact G.discountTrunc_tail rule hr.le hr' hM hpay n (m-n) x

theorem discountValue_bound (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    |G.discountValue rule rate x| ≤ M := by
  apply le_of_tendsto (G.discount_tendsto rule hr hr' hM hpay x).abs
  filter_upwards with n
  calc
    _ ≤ M * (1 - (1-rate)^n) := G.discountTrunc_bound rule hr.le hr' hpay n x
    _ ≤ M := by nlinarith [mul_nonneg hM (pow_nonneg (sub_nonneg.mpr hr') n)]

theorem discountValue_fixedPoint (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) :
    G.bellman rule rate (1-rate) (G.discountValue rule rate) = G.discountValue rule rate := by
  funext x
  have ht : Tendsto (fun n : ℕ => 2 * ((1-rate)^(n+1) * M)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr')
      (by linarith : 1-rate < 1)
    convert ((hp.mul_const ((1-rate)*M)).const_mul 2) using 1
    · funext n
      rw [pow_succ]
      ring
    · simp
  have hb (n : ℕ) :
      |G.bellman rule rate (1-rate) (G.discountValue rule rate) x -
        G.discountValue rule rate x| ≤ 2 * ((1-rate)^(n+1) * M) := by
    let v := G.discountTrunc rule rate (n+1) x
    calc
      _ = |(G.bellman rule rate (1-rate) (G.discountValue rule rate) x - v) +
        (v - G.discountValue rule rate x)| := by congr 1; ring
      _ ≤ |G.bellman rule rate (1-rate) (G.discountValue rule rate) x - v| +
        |v - G.discountValue rule rate x| := abs_add_le _ _
      _ ≤ (1-rate) * ((1-rate)^n * M) + (1-rate)^(n+1) * M := by
        apply add_le_add
        · exact G.bellman_abs_sub_le rule rate (1-rate) (sub_nonneg.mpr hr') x
            (fun i j => G.discountValue_tail rule hr hr' hM hpay n (G.next x i j))
        · rw [abs_sub_comm]
          exact G.discountValue_tail rule hr hr' hM hpay (n+1) x
      _ = _ := by rw [pow_succ]; ring
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

theorem discountValue_unique (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (f : X → ℝ) (hfixed : G.bellman rule rate (1-rate) f = f)
    {K : ℝ} (hf : ∀ x, |f x| ≤ K) :
    f = G.discountValue rule rate := by
  funext x
  have hfiter (n : ℕ) : (G.bellman rule rate (1-rate))^[n] f = f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfixed]
  have h (n : ℕ) :
      |f x - G.discountTrunc rule rate n x| ≤ (1-rate)^n * K := by
    have h' := G.iterate_abs_sub_le rule rate (1-rate) (sub_nonneg.mpr hr')
      (g := fun _ => 0) (fun x => by simpa using hf x) n x
    rw [hfiter, ← G.evaluation_iterate] at h'
    exact h'
  have ht : Tendsto (fun n : ℕ => (1-rate)^n * K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr')
      (by linarith : 1-rate < 1)).mul_const K
  have hl : Tendsto (fun n => |f x - G.discountTrunc rule rate n x|) atTop
      (𝓝 |f x - G.discountValue rule rate x|) :=
    (tendsto_const_nhds.sub (G.discount_tendsto rule hr hr' hM hpay x)).abs
  have hz := le_of_tendsto_of_tendsto' hl ht h
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

/-- A deterministic entrywise perturbation costs at most its uniform size,
even for the infinite normalized discount. -/
theorem discountValue_perturbation (H : Game X I J) (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M N C : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hG : ∀ x i j, |G.reward x i j| ≤ M) (hH : ∀ x i j, |H.reward x i j| ≤ N)
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (hpay : ∀ x i j, |G.reward x i j - H.reward x i j| ≤ C) (x : X) :
    |G.discountValue rule rate x - H.discountValue rule rate x| ≤ C := by
  apply le_of_tendsto ((G.discount_tendsto rule hr hr' hM hG x).sub
    (H.discount_tendsto rule hr hr' hN hH x)).abs
  filter_upwards with n
  calc
    _ ≤ C * (1 - (1-rate)^n) :=
      G.discountTrunc_perturbation H rule hr.le hr' hnext hpay n x
    _ ≤ C := by nlinarith [mul_nonneg hC (pow_nonneg (sub_nonneg.mpr hr') n)]

end Game
end
end FiniteRange.Games
