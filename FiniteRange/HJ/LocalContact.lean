import FiniteRange.HJ.Affine
import Mathlib.Topology.Order.Compact

noncomputable section

namespace FiniteRange.HJ

open scoped NNReal

variable {d : ℕ}

/-- The Lipschitz bound on the actual closed ball on which a witness is tested. -/
def ContactLipschitz (P R : ℝ) (w : Space d → ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → |w x - w y| ≤ P * ‖x - y‖

/-- The local plane tests of A7, expressed by existence of a point giving the
comparison bound. On the compact base ball the minimum is attained for
Lipschitz witnesses, so this is the manuscript's minimum test. -/
def ContactAt (b : ℝ → Space d → Space d → ℝ) (M P R v c : ℝ)
    (q y : Space d) : Prop :=
  ∃ w : Space d → ℝ, w 0 = 0 ∧ ContactLipschitz P R w ∧
    (∀ z, ‖z‖ ≤ R → plane q z - v * ‖z‖ ≤ w z) ∧
    (∀ ξ h z, ‖ξ‖ ≤ P → 0 < h → ‖z‖ + M * h ≤ R →
      ∃ k : Space d, ‖k‖ ≤ M * h ∧
        w (z + k) - w z - plane ξ k ≤ h * (b h (y + z) ξ - c))

theorem ContactAt.restrict {b : ℝ → Space d → Space d → ℝ} {M P R R' v v' c : ℝ}
    {q y : Space d} (h : ContactAt b M P R' v' c q y) (hR : R ≤ R')
    (hv : v' ≤ v) : ContactAt b M P R v c q y := by
  obtain ⟨w, hw0, hLip, hbase, htest⟩ := h
  refine ⟨w, hw0, ?_, ?_, ?_⟩
  · intro x z hx hz
    exact hLip x z (hx.trans hR) (hz.trans hR)
  · intro z hz
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hv (norm_nonneg z)) _).trans
      (hbase z (hz.trans hR))
  · intro ξ t z hξ ht hz
    exact htest ξ t z hξ ht (hz.trans hR)

theorem contactLipschitz_continuousOn {P R : ℝ} {w : Space d → ℝ}
    (hP : 0 ≤ P) (h : ContactLipschitz P R w) :
    ContinuousOn w (Metric.closedBall 0 R) := by
  have hL : LipschitzOnWith (⟨P, hP⟩ : ℝ≥0) w (Metric.closedBall 0 R) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    change dist (w x) (w y) ≤ P * dist x y
    rw [Real.dist_eq, dist_eq_norm]
    exact h x y (by simpa [Metric.mem_closedBall] using hx)
      (by simpa [Metric.mem_closedBall] using hy)
  exact hL.continuousOn

/-- The flat-through-`10R` penalty in G1. -/
def contactPenalty (R v : ℝ) (z : Space d) : ℝ :=
  v * max (‖z‖ - 10 * R) 0

theorem contactPenalty_lipschitz {R v : ℝ} (hv : 0 ≤ v) :
    SpatialLipschitz v (contactPenalty (d := d) R v) := by
  intro x y
  unfold contactPenalty
  rw [← mul_sub, abs_mul, abs_of_nonneg hv]
  apply mul_le_mul_of_nonneg_left _ hv
  calc
    _ ≤ |(‖x‖ - 10 * R) - (‖y‖ - 10 * R)| := abs_max_sub_max_le_abs _ _ _
    _ = |‖x‖ - ‖y‖| := by ring_nf
    _ ≤ ‖x - y‖ := abs_norm_sub_norm_le _ _

theorem contactPenalty_zero {R v : ℝ} {z : Space d} (hz : ‖z‖ ≤ 10 * R) :
    contactPenalty R v z = 0 := by
  simp [contactPenalty, max_eq_right (sub_nonpos.mpr hz)]

/-- G1, deterministic splitting of a parent local contact. The scale inequality
is satisfied by the manuscript's given `N_i` and `v_i`. -/
theorem contact_split {b : ℝ → Space d → Space d → ℝ}
    {M P R R' v v' c s : ℝ} {q y : Space d}
    (hM : 0 < M) (hs : 0 < s) (hR : R = M * s) (hR' : 11 * R ≤ R')
    (hv' : 0 ≤ v') (hv : v' ≤ v)
    (hgap : 10 * v * R < (v - v') * (R' - R))
    (hq : ‖q‖ ≤ P) (hy : ‖y‖ ≤ R')
    (h : ContactAt b M P R' v' c q y) :
    (∃ z : Space d, ‖z‖ ≤ 2 * R' ∧ c ≤ b s z q) ∨
      (∃ z : Space d, ‖z‖ ≤ 2 * R' ∧ 9 * R < ‖z - y‖ ∧
        ContactAt b M P R v c q y ∧ ContactAt b M P R v c q z) := by
  have hRpos : 0 < R := by rw [hR]; exact mul_pos hM hs
  have hRle : R ≤ R' := by linarith
  have hv0 : 0 ≤ v := hv'.trans hv
  have hP := (norm_nonneg q).trans hq
  have hsmall := h.restrict hRle hv
  obtain ⟨w, hw0, hLip, hbase, htest⟩ := h
  let F : Space d → ℝ := fun z => w z - plane q z + contactPenalty R v z
  have hc : ContinuousOn F (Metric.closedBall 0 R') := by
    have hp := spatialLipschitz_uniformContinuous hP (plane_lipschitz hq)
    have hpen := spatialLipschitz_uniformContinuous hv0 (contactPenalty_lipschitz (d := d) (R := R) hv0)
    exact ((contactLipschitz_continuousOn hP hLip).sub hp.continuous.continuousOn).add
      hpen.continuous.continuousOn
  have hzero : (0 : Space d) ∈ Metric.closedBall 0 R' := by
    simp [Metric.mem_closedBall, hRpos.le.trans hRle]
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall (0 : Space d) R').exists_isMinOn
    ⟨0, hzero⟩ hc
  have hzn : ‖z‖ ≤ R' := by simpa [Metric.mem_closedBall] using hz
  have hF0 : F 0 = 0 := by
    rw [show F 0 = w 0 - plane q 0 + contactPenalty R v 0 from rfl,
      contactPenalty_zero (by simpa using (show 0 ≤ 10 * R by linarith))]
    simp [hw0, plane]
  have hFz : F z ≤ 0 := hF0 ▸ hmin hzero
  have hzin : ‖z‖ < R' - R := by
    by_contra! hout
    have hpen : contactPenalty R v z = v * (‖z‖ - 10 * R) := by
      unfold contactPenalty
      rw [max_eq_left (by linarith)]
    have hFz' : (v - v') * ‖z‖ - 10 * v * R ≤ F z := by
      have hb := hbase z hzn
      change _ ≤ w z - plane q z + contactPenalty R v z
      rw [hpen]
      nlinarith
    have hpos : 0 < (v - v') * ‖z‖ - 10 * v * R := by
      have := mul_le_mul_of_nonneg_left hout (sub_nonneg.mpr hv)
      linarith
    linarith
  have hmin' : ∀ ζ : Space d, ‖ζ‖ ≤ R' →
      w z - plane q z + contactPenalty R v z ≤
      w ζ - plane q ζ + contactPenalty R v ζ := by
    intro ζ hζ
    exact hmin (by simpa [Metric.mem_closedBall] using hζ)
  have hcenter : ‖y + z‖ ≤ 2 * R' := (norm_add_le _ _).trans (by linarith)
  by_cases hnear : ‖z‖ ≤ 9 * R
  · obtain ⟨k, hk, ht⟩ := htest q s z hq hs (by linarith)
    have hkn : ‖k‖ ≤ R := by linarith
    have hzk : ‖z + k‖ ≤ 10 * R := (norm_add_le _ _).trans (by linarith)
    have hcmp := hmin' (z + k) (hzk.trans (by linarith))
    rw [contactPenalty_zero (show ‖z‖ ≤ 10 * R by linarith),
      contactPenalty_zero hzk] at hcmp
    have hplane : plane q (z + k) = plane q z + plane q k := by simp [plane, inner_add_right]
    have hb : 0 ≤ s * (b s (y + z) q - c) := by linarith
    exact Or.inl ⟨y + z, hcenter, sub_nonneg.mp (nonneg_of_mul_nonneg_right hb hs)⟩
  · have hsep : 9 * R < ‖(y + z) - y‖ := by simpa using lt_of_not_ge hnear
    right
    refine ⟨y + z, hcenter, hsep, hsmall, ?_⟩
    let w' : Space d → ℝ := fun ζ => w (z + ζ) - w z
    have hin : ∀ ζ : Space d, ‖ζ‖ ≤ R → ‖z + ζ‖ ≤ R' := by
      intro ζ hζ
      exact (norm_add_le _ _).trans (by linarith)
    refine ⟨w', by simp [w'], ?_, ?_, ?_⟩
    · intro a b ha hb
      have hh := hLip (z + a) (z + b) (hin a ha) (hin b hb)
      change |w (z + a) - w z - (w (z + b) - w z)| ≤ _
      rw [show w (z + a) - w z - (w (z + b) - w z) = w (z + a) - w (z + b) by ring]
      rw [show z + a - (z + b) = a - b by abel] at hh
      exact hh
    · intro ζ hζ
      have hh := hmin' (z + ζ) (hin ζ hζ)
      have hpen := (le_abs_self (contactPenalty R v (z + ζ) - contactPenalty R v z)).trans
        (contactPenalty_lipschitz (R := R) hv0 (z + ζ) z)
      rw [add_sub_cancel_left] at hpen
      have hplane : plane q (z + ζ) = plane q z + plane q ζ := by simp [plane, inner_add_right]
      change plane q ζ - v * ‖ζ‖ ≤ w (z + ζ) - w z
      linarith
    · intro ξ t a hξ ht ha
      have ha' : ‖z + a‖ + M * t ≤ R' := by
        linarith [norm_add_le z a]
      obtain ⟨k, hk, hh⟩ := htest ξ t (z + a) hξ ht ha'
      refine ⟨k, hk, ?_⟩
      change w (z + (a + k)) - w z - (w (z + a) - w z) - plane ξ k ≤
        t * (b t (y + z + a) ξ - c)
      rw [← add_assoc z a k]
      rw [← add_assoc y z a] at hh
      linarith

end FiniteRange.HJ
