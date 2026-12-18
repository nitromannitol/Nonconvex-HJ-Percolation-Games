import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.Nat

/-! L7: an exponential fixed-tolerance deviation is smaller than every
inverse power of the horizon. The same constants work uniformly in
any additional index of the estimated event. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {A : Type*}

theorem exponential_tail_power (F : ℕ→A→ℝ) {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (h : ∀ᶠ n : ℕ in atTop, ∀ a, F n a≤C*Real.exp (-c*n)) (P : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a, F n a≤1/(n:ℝ)^P := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)^P)*Real.exp (-c*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P:ℝ) c hc).comp tendsto_natCast_atTop_atTop
  have hsmall := (Metric.tendsto_nhds.mp ht) (1/C) (by positivity)
  filter_upwards [h,hsmall,eventually_gt_atTop 0] with n hn hsmall hn' a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hsmall
  have hmul := (lt_div_iff₀ hC).mp hsmall
  have hpos : 0<(n:ℝ)^P := by positivity
  apply (le_div_iff₀ hpos).mpr
  have hh := mul_le_mul_of_nonneg_right (hn a) hpos.le
  nlinarith only [hh,hmul]

end
end FiniteRange.Games
