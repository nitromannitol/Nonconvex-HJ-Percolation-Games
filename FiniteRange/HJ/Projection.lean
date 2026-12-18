import FiniteRange.HJ.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The radial projection on the closed Euclidean momentum ball. -/
def radialProjection (R : ℝ) (p : Space d) : Space d :=
  if ‖p‖ ≤ R then p else (R / ‖p‖) • p

theorem radialProjection_eq {R : ℝ} {p : Space d} (hp : ‖p‖ ≤ R) :
    radialProjection R p = p := by simp [radialProjection, hp]

theorem radialProjection_norm_le {R : ℝ} (hR : 0 ≤ R) (p : Space d) :
    ‖radialProjection R p‖ ≤ R := by
  by_cases hp : ‖p‖ ≤ R
  · simp [radialProjection, hp]
  · have hpos : 0 < ‖p‖ := hR.trans_lt (lt_of_not_ge hp)
    rw [radialProjection, if_neg hp, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hpos.le)]
    exact le_of_eq (div_mul_cancel₀ R hpos.ne')

/-- Variational inequality for the nearest-point projection on the momentum
ball. The proof uses the Cauchy-Schwarz bound along the radial direction. -/
theorem radialProjection_inner {R : ℝ} (hR : 0 ≤ R) (p q : Space d)
    (hq : ‖q‖ ≤ R) :
    ⟪p - radialProjection R p, q - radialProjection R p⟫ ≤ 0 := by
  by_cases hp : ‖p‖ ≤ R
  · simp [radialProjection, hp]
  have hpos : 0 < ‖p‖ := hR.trans_lt (lt_of_not_ge hp)
  have hk : 0 ≤ 1 - R / ‖p‖ := sub_nonneg.mpr
    ((div_le_iff₀ hpos).mpr (by linarith [lt_of_not_ge hp]))
  rw [radialProjection, if_neg hp, show p - (R / ‖p‖) • p =
    (1 - R / ‖p‖) • p by rw [sub_smul, one_smul],
    real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  apply mul_nonpos_of_nonneg_of_nonpos hk
  have hbound : ⟪p, q⟫ ≤ ‖p‖ * R :=
    (real_inner_le_norm p q).trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  have he : R / ‖p‖ * ‖p‖ ^ 2 = ‖p‖ * R := by field_simp
  linarith

/-- Nonexpansiveness of radial projection, required in the X3 application. -/
theorem radialProjection_nonexpansive {R : ℝ} (hR : 0 ≤ R) (p q : Space d) :
    ‖radialProjection R p - radialProjection R q‖ ≤ ‖p - q‖ := by
  let u := radialProjection R p
  let v := radialProjection R q
  have h₁ : ⟪p - u, v - u⟫ ≤ 0 := radialProjection_inner hR p v
    (radialProjection_norm_le hR q)
  have h₂ : ⟪q - v, u - v⟫ ≤ 0 := radialProjection_inner hR q u
    (radialProjection_norm_le hR p)
  have h₁' : 0 ≤ ⟪p - u, u - v⟫ := by
    rw [show v - u = -(u - v) from (neg_sub u v).symm, inner_neg_right] at h₁
    linarith
  have hineq : ‖u - v‖ ^ 2 ≤ ⟪p - q, u - v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left] at *
    linarith
  have hprod : ‖u - v‖ ^ 2 ≤ ‖p - q‖ * ‖u - v‖ :=
    hineq.trans (real_inner_le_norm _ _)
  change ‖u - v‖ ≤ ‖p - q‖
  by_contra! hbad
  nlinarith [mul_pos (norm_nonneg (p - q) |>.trans_lt hbad) (sub_pos.mpr hbad)]

end FiniteRange.HJ
