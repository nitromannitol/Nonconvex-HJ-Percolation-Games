import FiniteRange.HJ.TrapProfile
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section

namespace FiniteRange.HJ

open Filter MeasureTheory
open scoped Topology

/-- A concrete choice of the rapidly increasing radii in H2.
It starts at m=0, so its restriction to m≥2 has the required R₂≥2. -/
def trapScale (m : ℕ) : ℝ := (2 : ℝ) ^ (4 ^ m : ℕ)

def trapDistance (m : ℕ) : ℝ := trapScale m ^ 2

def trapTime (m : ℕ) : ℝ := trapScale m ^ 3

def trapIntensity (d m : ℕ) : ℝ := (trapScale m ^ d)⁻¹

theorem trapScale_pos (m : ℕ) : 0 < trapScale m := by unfold trapScale; positivity

theorem trapScale_succ (m : ℕ) : trapScale (m + 1) = trapScale m ^ 4 := by
  simp [trapScale, pow_succ (4 : ℕ), pow_mul]

theorem trapScale_two_le (m : ℕ) : 2 ≤ trapScale m := by
  unfold trapScale
  have hm : 1 ≤ (4 : ℕ) ^ m := one_le_pow₀ (by norm_num)
  calc
    (2 : ℝ) = 2 ^ (1 : ℕ) := by simp
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm

theorem pow_two_le_trapScale (m : ℕ) : (2 : ℝ) ^ m ≤ trapScale m := by
  unfold trapScale
  apply pow_le_pow_right₀ (by norm_num)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have hp : 1 ≤ (4 : ℕ) ^ m := one_le_pow₀ (by norm_num)
    omega

theorem trapScale_tendsto : Tendsto trapScale atTop atTop :=
  tendsto_atTop_mono pow_two_le_trapScale (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem trapTime_tendsto : Tendsto trapTime atTop atTop := by
  apply tendsto_atTop_mono (f := trapScale)
  · intro m
    exact le_self_pow₀ ((show (1 : ℝ) ≤ 2 by norm_num).trans (trapScale_two_le m)) (by norm_num)
  · exact trapScale_tendsto

theorem trapIntensity_nonneg (d m : ℕ) : 0 ≤ trapIntensity d m := by
  unfold trapIntensity
  exact inv_nonneg.mpr (pow_nonneg (trapScale_pos m).le _)

theorem trapIntensity_inv_geometric {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    trapIntensity d m ≤ (1 / 2 : ℝ) ^ m := by
  have hR : 1 ≤ trapScale m := (show (1 : ℝ) ≤ 2 by norm_num).trans (trapScale_two_le m)
  have hpow : trapScale m ≤ trapScale m ^ d := by
    simpa using pow_le_pow_right₀ hR hd
  unfold trapIntensity
  rw [one_div, inv_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr ((pow_two_le_trapScale m).trans hpow)

theorem trapIntensity_summable {d : ℕ} (hd : 1 ≤ d) :
    Summable (trapIntensity d) :=
  Summable.of_nonneg_of_le (trapIntensity_nonneg d) (trapIntensity_inv_geometric hd)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- The probability error term with polynomial spatial-net size is summable. -/
theorem trap_poly_error_summable {d : ℕ} (hd : 1 ≤ d) :
    Summable (fun m : ℕ => (m : ℝ) ^ d / trapScale m ^ d) := by
  have hs : Summable (fun m : ℕ => (m : ℝ) ^ d * (1 / 2 : ℝ) ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro m
    have hR := trapScale_pos m
    positivity
  · intro m
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (trapIntensity_inv_geometric hd m) (by positivity)

/-- The void-probability contribution in H2 is also summable in every
positive dimension. -/
theorem trap_void_error_summable {d : ℕ} (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℕ => ((m : ℝ) * trapScale m) ^ d *
      Real.exp (-a * trapScale m ^ d)) := by
  have hs := (trap_poly_error_summable hd).mul_left (2 / a ^ 2)
  apply Summable.of_nonneg_of_le _ _ hs
  · intro m
    have hR := trapScale_pos m
    positivity
  · intro m
    let r := trapScale m ^ d
    have hr : 0 < r := pow_pos (trapScale_pos m) d
    have har : 0 < a * r := mul_pos ha hr
    have he := Real.pow_div_factorial_le_exp (a * r) har.le 2
    norm_num [Nat.factorial] at he
    have heb : Real.exp (-(a * r)) ≤ 2 / (a * r) ^ 2 := by
      rw [Real.exp_neg]
      have hpos : 0 < (a * r) ^ 2 / 2 := by positivity
      have hh := (inv_le_inv₀ (Real.exp_pos (a * r)) hpos).mpr he
      rw [inv_div] at hh
      exact hh
    change ((m : ℝ) * trapScale m) ^ d * Real.exp (-a * r) ≤
      (2 / a ^ 2) * ((m : ℝ) ^ d / r)
    rw [mul_pow, neg_mul]
    change (m : ℝ) ^ d * r * Real.exp (-(a * r)) ≤ _
    calc
      _ ≤ (m : ℝ) ^ d * r * (2 / (a * r) ^ 2) :=
        mul_le_mul_of_nonneg_left heb (by positivity)
      _ = _ := by field_simp <;> ring

/-- The exact form of the exceptional probability upper bound in H2
is summable. -/
theorem trap_exception_summable {d : ℕ} (hd : 1 ≤ d) {a C : ℝ}
    (ha : 0 < a) :
    Summable (fun m : ℕ => C * ((m : ℝ) * trapScale m) ^ d *
      Real.exp (-a * trapScale m ^ d) + C * (m : ℝ) ^ d / trapScale m ^ d) := by
  have h := ((trap_void_error_summable hd ha).mul_left C).add
    ((trap_poly_error_summable hd).mul_left C)
  apply h.congr
  intro m
  ring

/-- The remaining deterministic error m/R_m vanishes. -/
theorem trap_relative_error_tendsto :
    Tendsto (fun m : ℕ => (m : ℝ) / trapScale m) atTop (𝓝 0) := by
  have hs := (trap_poly_error_summable (d := 1) (by norm_num))
  simpa using hs.tendsto_atTop_zero

/-- A single almost-sure event of eventual good Poisson geometry follows
from the summable exceptional probability bound, without independence in m. -/
theorem trap_eventually_good {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (hd : 1 ≤ d) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (E : ℕ → Set Ω)
    (hE : ∀ m, μ (E m) ≤ ENNReal.ofReal
      (C * ((m : ℝ) * trapScale m) ^ d * Real.exp (-a * trapScale m ^ d) +
        C * (m : ℝ) ^ d / trapScale m ^ d)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ E m := by
  have hs := trap_exception_summable hd (C := C) ha
  apply ae_eventually_notMem
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hE)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by have hR := trapScale_pos m; positivity) hs]
  exact ENNReal.ofReal_ne_top

end FiniteRange.HJ
