import FiniteRange.HJ.DoublingTests
import FiniteRange.HJ.Affine
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Smooth spatial localization used in the comparison of unbounded data. -/
def spatialGauge (x : Space d) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

theorem spatialGauge_pos (x : Space d) : 0 < spatialGauge x :=
  Real.sqrt_pos_of_pos (by positivity)

theorem spatialGauge_sq (x : Space d) : spatialGauge x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_le_spatialGauge (x : Space d) : ‖x‖ ≤ spatialGauge x := by
  by_contra! h
  nlinarith [spatialGauge_sq x, spatialGauge_pos x, mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (spatialGauge_pos x) (norm_nonneg x))]

theorem spatialGauge_lipschitz : SpatialLipschitz 1 (spatialGauge (d := d)) := by
  intro x y
  have hsum : 0 < spatialGauge x + spatialGauge y :=
    add_pos (spatialGauge_pos x) (spatialGauge_pos y)
  have hnorm : 0 ≤ ‖x‖ + ‖y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : |spatialGauge x - spatialGauge y| * (spatialGauge x + spatialGauge y) =
      |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
    rw [← abs_of_nonneg hsum.le, ← abs_of_nonneg hnorm, ← abs_mul, ← abs_mul]
    congr 1
    rw [show (spatialGauge x - spatialGauge y) * (spatialGauge x + spatialGauge y) =
      spatialGauge x ^ 2 - spatialGauge y ^ 2 by ring, spatialGauge_sq, spatialGauge_sq]
    ring
  rw [one_mul]
  apply le_of_mul_le_mul_right _ hsum
  calc
    _ = _ := he
    _ ≤ |‖x‖ - ‖y‖| * (spatialGauge x + spatialGauge y) :=
      mul_le_mul_of_nonneg_left (add_le_add (norm_le_spatialGauge x) (norm_le_spatialGauge y))
        (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) hsum.le

/-- The gauge gradient has norm at most one, uniformly in the location. -/
def gaugeMomentum (x : Space d) : Space d := (spatialGauge x)⁻¹ • x

theorem gaugeMomentum_norm_le (x : Space d) : ‖gaugeMomentum x‖ ≤ 1 := by
  unfold gaugeMomentum
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (spatialGauge_pos x)),
    inv_mul_eq_div]
  exact (div_le_iff₀ (spatialGauge_pos x)).mpr (by simpa using norm_le_spatialGauge x)

def localization (δ η : ℝ) (z : SpaceTime d) : ℝ :=
  δ * spatialGauge z.1 + η * z.2

theorem localization_contDiffAt (δ η : ℝ) (z : SpaceTime d) :
    ContDiffAt ℝ 1 (localization δ η) z := by
  unfold localization spatialGauge
  have hs : ContDiffAt ℝ 1 (fun y : SpaceTime d => ‖y.1‖ ^ 2) z :=
    contDiffAt_fst.norm_sq ℝ
  have hplus : ContDiffAt ℝ 1 (fun y : SpaceTime d => 1 + ‖y.1‖ ^ 2) z :=
    contDiffAt_const.add hs
  have hroot := hplus.sqrt (by positivity : (1 : ℝ) + ‖z.1‖ ^ 2 ≠ 0)
  exact (contDiffAt_const.mul hroot).add (contDiffAt_const.mul contDiffAt_snd)

/-- The actual first derivative of the localization in space-time. -/
theorem localization_derivative (δ η : ℝ) (z : SpaceTime d) :
    HasFDerivAt (localization δ η) (jet (δ • gaugeMomentum z.1) η) z := by
  have hsp : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ (Space d) ℝ) z :=
    hasFDerivAt_fst
  have htm : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (Space d) ℝ) z :=
    hasFDerivAt_snd
  have hn := (hsp.norm_sq.const_add 1).sqrt (by positivity : 1 + ‖z.1‖ ^ 2 ≠ 0)
  have hd := (hn.const_mul δ).add (htm.const_mul η)
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp [jet_apply, plane, gaugeMomentum, spatialGauge, real_inner_smul_left, smul_eq_mul]
  field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + ‖z.1‖ ^ 2)]
  simp

theorem localization_slice_lipschitz {δ : ℝ} (hδ : 0 ≤ δ) (η t : ℝ) :
    SpatialLipschitz δ (fun x : Space d => localization δ η (x, t)) := by
  intro x y
  change |δ * spatialGauge x + η * t - (δ * spatialGauge y + η * t)| ≤ _
  rw [show δ * spatialGauge x + η * t - (δ * spatialGauge y + η * t) =
    δ * (spatialGauge x - spatialGauge y) by ring, abs_mul, abs_of_nonneg hδ]
  exact mul_le_mul_of_nonneg_left (by simpa using spatialGauge_lipschitz x y) hδ

end FiniteRange.HJ
