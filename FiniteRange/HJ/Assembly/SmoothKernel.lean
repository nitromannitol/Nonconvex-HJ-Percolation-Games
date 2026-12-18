import FiniteRange.HJ.MomentumSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The kernel existence part of X9 follows from the normalized
smooth bump function on a finite-dimensional inner product space. -/
open MeasureTheory
namespace FiniteRange.HJ

theorem smooth_kernel (d : ℕ) : KernelX9 d := by
  intro ε hε
  let f : ContDiffBump (0 : Space d) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  refine ⟨⟨f.normed volume,f.contDiff_normed,f.nonneg_normed,
    f.hasCompactSupport_normed,?_,f.integral_normed⟩⟩
  intro x hx
  by_contra hn
  have hs : x ∈ Function.support (f.normed volume) := hn
  rw [f.support_normed_eq,Metric.mem_ball,dist_zero_right] at hs
  exact hx.not_gt hs

end FiniteRange.HJ
