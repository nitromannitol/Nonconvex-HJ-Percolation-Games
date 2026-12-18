import FiniteRange.HJ.LocalContact
import FiniteRange.HJ.ContactStep

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- A short-time evolution inequality implies the local plane test in A7.
A minimizer exists on the compact domain-of-dependence ball. -/
theorem contact_plane_test {S : Evolution d} {P M h c : ℝ}
    (hM : 0 ≤ M) (hh : 0 < h) (hadd : AddsConstants S)
    (hloc : LocalOrder S P M) {w : Space d → ℝ}
    (hw : SpatialLipschitz P w) (x ξ : Space d) (hξ : ‖ξ‖ ≤ P)
    (hstep : S h w x ≤ w x - c * h) :
    ∃ k : Space d, ‖k‖ ≤ M * h ∧
      w (x + k) - w x - plane ξ k ≤ h * (affineDecrease S h x ξ - c) := by
  have hP := (norm_nonneg ξ).trans hξ
  have hwu := spatialLipschitz_uniformContinuous hP hw
  have hξu := spatialLipschitz_uniformContinuous hP (plane_lipschitz hξ)
  let F : Space d → ℝ := fun k => w (x + k) - plane ξ k
  have hc : Continuous F :=
    (hwu.continuous.comp (continuous_const.add continuous_id)).sub hξu.continuous
  have hball0 : (0 : Space d) ∈ Metric.closedBall 0 (M * h) := by
    simp [Metric.mem_closedBall, mul_nonneg hM hh.le]
  obtain ⟨k, hk, hmin⟩ :=
    (isCompact_closedBall (0 : Space d) (M * h)).exists_isMinOn ⟨0, hball0⟩
      hc.continuousOn
  let a := F k
  have hbase : ∀ z ∈ Metric.closedBall x (M * h),
      plane ξ z + (a - plane ξ x) ≤ w z := by
    intro z hz
    have hz' : z - x ∈ Metric.closedBall (0 : Space d) (M * h) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hle := hmin hz'
    change w (x + (z - x)) - plane ξ (z - x) ≥ a at hle
    rw [show x + (z - x) = z by abel, ← plane_sub] at hle
    linarith
  have hcmp := hloc (fun z => plane ξ z + (a - plane ξ x)) w
    (spatialLipschitz_add_const (plane_lipschitz hξ) _) hw h hh x hbase
  rw [hadd h hh.le (plane ξ) hξu] at hcmp
  change S h (plane ξ) x + (a - plane ξ x) ≤ S h w x at hcmp
  have he := recover_plane_evolution S hh x ξ
  refine ⟨k, by simpa [Metric.mem_closedBall] using hk, ?_⟩
  rw [show w (x + k) - w x - plane ξ k = a - w x by dsimp [a, F]; ring]
  nlinarith

/-- A7, construction of a normalized local contact from D7's whole-space
contact witness, on any sufficiently small radius. -/
theorem local_contact_of_witness {S : Evolution d} {P M R v c C T η : ℝ}
    {p q y : Space d} {w : Space d → ℝ}
    (hM : 1 ≤ M) (_hR : 0 ≤ R) (hRsmall : R < η * T / C)
    (hP : ‖p‖ + C ≤ P) (_hC : 0 ≤ C)
    (hv : ‖q - p‖ ≤ v) (hadd : AddsConstants S) (hloc : LocalOrder S P M)
    (hLip : SpatialLipschitz C (fun x => w x - plane p x))
    (hplane : ∀ z, plane p z ≤ w (y + z) ∧ w (y + z) ≤ plane p z + C * ‖z‖)
    (hstep : ∀ z h, ‖z‖ < η * T / C → 0 < h → h < η * T / C →
      S h w (y + z) ≤ w (y + z) - c * h) :
    ContactAt (affineDecrease S) M P R v c q y := by
  have hwp : SpatialLipschitz P w := by
    intro x z
    rw [show w x - w z = (w x - plane p x - (w z - plane p z)) +
        (plane p x - plane p z) by ring]
    calc
      _ ≤ |w x - plane p x - (w z - plane p z)| + |plane p x - plane p z| := abs_add_le _ _
      _ ≤ C * ‖x - z‖ + ‖p‖ * ‖x - z‖ :=
        add_le_add (hLip x z) (plane_lipschitz le_rfl x z)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hP) (norm_nonneg (x - z))]
  let f : Space d → ℝ := fun z => w (y + z)
  have hw0 : f 0 = 0 := by
    have hh := hplane 0
    have h₁ : 0 ≤ w y := by simpa [plane] using hh.1
    have h₂ : w y ≤ 0 := by simpa [plane] using hh.2
    simpa [f] using le_antisymm h₂ h₁
  refine ⟨f, hw0, ?_, ?_, ?_⟩
  · intro a b ha hb
    have hh := hwp (y + a) (y + b)
    rw [show y + a - (y + b) = a - b by abel] at hh
    exact hh
  · intro z hz
    have hdiff : plane q z - plane p z ≤ v * ‖z‖ :=
      (le_abs_self _).trans ((by rw [plane_sub_slope]; exact abs_real_inner_le_norm _ _ :
        |plane q z - plane p z| ≤ ‖q - p‖ * ‖z‖).trans
        (mul_le_mul_of_nonneg_right hv (norm_nonneg z)))
    exact (show plane q z - v * ‖z‖ ≤ plane p z by linarith).trans (hplane z).1
  · intro ξ h z hξ hh hz
    have hzn : ‖z‖ < η * T / C := by
      have hx : 0 ≤ M * h := mul_nonneg (zero_le_one.trans hM) hh.le
      linarith
    have ht : h < η * T / C := by
      have hMh := mul_le_mul_of_nonneg_right hM hh.le
      linarith [norm_nonneg z]
    obtain ⟨k, hk, hbound⟩ := contact_plane_test (zero_le_one.trans hM) hh hadd hloc
      hwp (y + z) ξ hξ (hstep z h hzn hh ht)
    refine ⟨k, hk, ?_⟩
    simpa only [f, add_assoc] using hbound

/-- The specific penalty sizes from A7 satisfy G1's separation inequality. -/
theorem contact_scale_gap {u R : ℝ} (hu : 0 < u) (hR : 0 < R) (i : ℕ) :
    10 * (u * (1 + (2 : ℝ) ^ (-(i : ℤ)))) * R <
      (u * (1 + (2 : ℝ) ^ (-(i : ℤ))) -
        u * (1 + (2 : ℝ) ^ (-((i + 1 : ℕ) : ℤ)))) *
      ((64 * (2 : ℝ) ^ i) * R - R) := by
  have htwo : 0 < (2 : ℝ) ^ i := by positivity
  have hpow : 1 ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  rw [Nat.cast_add, Nat.cast_one]
  rw [show -((i : ℤ) + 1) = -(i : ℤ) - 1 by ring]
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_neg, zpow_natCast]
  field_simp
  nlinarith [mul_pos hu hR, mul_nonneg (sub_nonneg.mpr hpow) (mul_nonneg hu.le hR.le)]

end FiniteRange.HJ
