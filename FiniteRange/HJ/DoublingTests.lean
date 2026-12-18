import FiniteRange.HJ.Viscosity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The spatial and temporal quadratic penalty in D1. -/
def quadraticPenalty (ε : ℝ) (y z : SpaceTime d) : ℝ :=
  (2 * ε)⁻¹ * (‖z.1 - y.1‖ ^ 2 + (z.2 - y.2) ^ 2)

def topPenalty (α T : ℝ) (z : SpaceTime d) : ℝ := α / (T - z.2)

theorem quadraticPenalty_contDiff (ε : ℝ) (y : SpaceTime d) :
    ContDiff ℝ 1 (quadraticPenalty ε y) := by
  unfold quadraticPenalty
  have hs : ContDiff ℝ 1 (fun z : SpaceTime d => z.1 - y.1) := by fun_prop
  have ht : ContDiff ℝ 1 (fun z : SpaceTime d => (z.2 - y.2) ^ 2) := by fun_prop
  exact contDiff_const.mul ((hs.norm_sq ℝ).add ht)

theorem quadraticPenalty_derivative {ε : ℝ} (hε : ε ≠ 0) (y z : SpaceTime d) :
    HasFDerivAt (quadraticPenalty ε y)
      (jet (ε⁻¹ • (z.1 - y.1)) ((z.2 - y.2) / ε)) z := by
  have hsp : HasFDerivAt (fun a : SpaceTime d => a.1 - y.1)
      (ContinuousLinearMap.fst ℝ (Space d) ℝ) z :=
    hasFDerivAt_fst.sub_const y.1
  have htm : HasFDerivAt (fun a : SpaceTime d => a.2 - y.2)
      (ContinuousLinearMap.snd ℝ (Space d) ℝ) z :=
    hasFDerivAt_snd.sub_const y.2
  have hd := (hsp.norm_sq.add (htm.pow 2)).const_mul (2 * ε)⁻¹
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro a
  simp [jet_apply, plane, real_inner_smul_left, smul_eq_mul, inner_sub_left]
  field_simp

theorem topPenalty_contDiffAt {α T : ℝ} {z : SpaceTime d} (hz : z.2 < T) :
    ContDiffAt ℝ 1 (topPenalty α T) z := by
  unfold topPenalty
  have hden : T - z.2 ≠ 0 := (sub_pos.mpr hz).ne'
  fun_prop

theorem topPenalty_derivative {α T : ℝ} {z : SpaceTime d} (hz : z.2 < T) :
    HasFDerivAt (topPenalty α T) (jet 0 (α / (T - z.2) ^ 2)) z := by
  have hden : T - z.2 ≠ 0 := (sub_pos.mpr hz).ne'
  have hs : HasDerivAt (fun t : ℝ => T - t) (-1) z.2 :=
    (hasDerivAt_id' z.2).const_sub T
  have hrec := (hs.inv hden).const_mul α
  have hrec' : HasDerivAt (fun t : ℝ => α / (T - t)) (α / (T - z.2) ^ 2) z.2 := by
    have hh : HasDerivAt (fun t : ℝ => α * (T - t)⁻¹)
        (α * (-(-1 : ℝ) / (T - z.2) ^ 2)) z.2 := hrec
    simpa only [neg_neg, one_div, mul_one, one_mul, div_eq_mul_inv] using hh
  have hd := hrec'.comp_hasFDerivAt z
    (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (Space d) ℝ) z)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro a
  simp [jet_apply, plane, smul_eq_mul]

theorem jet_add (p q : Space d) (r s : ℝ) :
    jet p r + jet q s = jet (p + q) (r + s) := by
  apply ContinuousLinearMap.ext
  intro a
  simp [plane, inner_add_left]
  ring

theorem jet_neg (p : Space d) (r : ℝ) :
    -jet p r = jet (-p) (-r) := by
  apply ContinuousLinearMap.ext
  intro a
  simp only [neg_apply, jet_apply, plane, inner_neg_left]
  ring

/-- The upper and lower tests at a maximum of the doubled objective in a
compact cylinder give identical spatial slopes and a strict positive time
derivative gap. -/
theorem doubling_viscosity_inequality {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u w : SpaceTime d → ℝ} {ε α T : ℝ} {z y : SpaceTime d}
    (hε : 0 < ε) (hz : z ∈ D) (hy : y ∈ D) (hzt : z.2 < T) (hyt : y.2 < T)
    (hsub : IsSubsolution H D u) (hsup : IsSupersolution H D w)
    (hmax : IsLocalMax (fun a => u a - (quadraticPenalty ε y a + topPenalty α T a)) z)
    (hmin : IsLocalMin (fun a => w a - (-quadraticPenalty ε z a - topPenalty α T a)) y) :
    α / (T - z.2) ^ 2 + α / (T - y.2) ^ 2 ≤
      H (ε⁻¹ • (z.1 - y.1)) y.1 - H (ε⁻¹ • (z.1 - y.1)) z.1 := by
  let φ := fun a => quadraticPenalty ε y a + topPenalty α T a
  let ψ := fun a => -quadraticPenalty ε z a - topPenalty α T a
  have hφ : ContDiffAt ℝ 1 φ z :=
    (quadraticPenalty_contDiff ε y).contDiffAt.add (topPenalty_contDiffAt hzt)
  have hψ : ContDiffAt ℝ 1 ψ y :=
    (quadraticPenalty_contDiff ε z).contDiffAt.neg.sub (topPenalty_contDiffAt hyt)
  have hφd := (quadraticPenalty_derivative hε.ne' y z).add (topPenalty_derivative (α := α) hzt)
  rw [jet_add, add_zero] at hφd
  have hψd := (quadraticPenalty_derivative hε.ne' z y).neg.sub (topPenalty_derivative (α := α) hyt)
  have heq : -jet (ε⁻¹ • (y.1 - z.1)) ((y.2 - z.2) / ε) -
      jet 0 (α / (T - y.2) ^ 2) =
      jet (ε⁻¹ • (z.1 - y.1)) ((z.2 - y.2) / ε - α / (T - y.2) ^ 2) := by
    apply ContinuousLinearMap.ext
    intro a
    simp [jet_apply, plane, inner_sub_left, real_inner_smul_left]
    ring
  rw [heq] at hψd
  have hu := hsub.2 z hz φ hφ _ _ hφd (hmax.on D)
  have hw := hsup.2 y hy ψ hψ _ _ hψd (hmin.on D)
  linarith

end FiniteRange.HJ
