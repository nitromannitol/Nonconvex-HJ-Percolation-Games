import FiniteRange.HJ.LocalContact
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- The smoothed norm used in the ray argument (A9). -/
def smoothedNorm (a : ℝ) (z : Space d) : ℝ := Real.sqrt (‖z‖^2 + a^2)

theorem smoothedNorm_pos {a : ℝ} (ha : 0 < a) (z : Space d) :
    0 < smoothedNorm a z := Real.sqrt_pos_of_pos (by positivity)

theorem smoothedNorm_sq (a : ℝ) (z : Space d) :
    smoothedNorm a z ^ 2 = ‖z‖^2 + a^2 :=
  Real.sq_sqrt (by positivity)

theorem norm_le_smoothedNorm {a : ℝ} (ha : 0 < a) (z : Space d) :
    ‖z‖ ≤ smoothedNorm a z := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h)
    (add_pos_of_nonneg_of_pos (norm_nonneg z) (smoothedNorm_pos ha z))
  nlinarith [smoothedNorm_sq a z]

theorem radius_le_smoothedNorm {a : ℝ} (ha : 0 < a) (z : Space d) :
    a ≤ smoothedNorm a z := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (add_pos ha (smoothedNorm_pos ha z))
  nlinarith [smoothedNorm_sq a z, sq_nonneg ‖z‖]

/-- A quadratic upper tangent estimate for the smoothed norm, proved
directly from concavity of square root and the Hilbert norm identity. -/
theorem smoothedNorm_tangent {a : ℝ} (ha : 0 < a) (z v : Space d) :
    smoothedNorm a (z+v) - smoothedNorm a z -
      (smoothedNorm a z)⁻¹ * plane z v ≤ ‖v‖^2 / (2 * smoothedNorm a z) := by
  have hp := smoothedNorm_pos ha z
  have hs := smoothedNorm_sq a z
  have ht := smoothedNorm_sq a (z+v)
  have hnorm : ‖z+v‖^2 = ‖z‖^2 + 2*plane z v + ‖v‖^2 := by
    rw [norm_add_sq_real, plane]
  have hquad : 2 * smoothedNorm a z *
      (smoothedNorm a (z+v) - smoothedNorm a z) ≤
      2*plane z v + ‖v‖^2 := by
    nlinarith [sq_nonneg (smoothedNorm a (z+v)-smoothedNorm a z)]
  apply (le_div_iff₀ (show 0 < 2 * smoothedNorm a z by positivity)).mpr
  have he : (smoothedNorm a (z+v) - smoothedNorm a z -
      (smoothedNorm a z)⁻¹ * plane z v) * (2*smoothedNorm a z) =
      2*smoothedNorm a z*(smoothedNorm a (z+v)-smoothedNorm a z) - 2*plane z v := by
    field_simp [hp.ne']
  rw [he]
  linarith

def rayPlane (center : Space d) (k a : ℝ) (z : Space d) : ℝ :=
  plane center z - k * smoothedNorm a z

def rayMomentum (center : Space d) (k a : ℝ) (z : Space d) : Space d :=
  center - (k / smoothedNorm a z) • z

theorem rayMomentum_mem_ball {center : Space d} {a k : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (z : Space d) :
    ‖rayMomentum center k a z - center‖ ≤ k := by
  rw [rayMomentum, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hk (smoothedNorm_pos ha z).le)]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (smoothedNorm_pos ha z)).mpr
    (mul_le_mul_of_nonneg_left (norm_le_smoothedNorm ha z) hk)

/-- Smooth plane error in A9, at most k/(2a) times the square of the
step length. -/
theorem rayPlane_tangent_lower {center : Space d} {a k : ℝ}
    (ha : 0 < a) (hk : 0 ≤ k) (z v : Space d) :
    -(k * ‖v‖^2 / (2*a)) ≤
      rayPlane center k a (z+v) - rayPlane center k a z -
        plane (rayMomentum center k a z) v := by
  have ht := smoothedNorm_tangent ha z v
  have hpos := smoothedNorm_pos ha z
  have hden := mul_le_mul_of_nonneg_left (radius_le_smoothedNorm ha z) (by norm_num : 0 ≤ (2:ℝ))
  have hbound : ‖v‖^2/(2*smoothedNorm a z) ≤ ‖v‖^2/(2*a) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  have hineq := mul_le_mul_of_nonneg_left (ht.trans hbound) hk
  unfold rayPlane rayMomentum
  simp only [plane, inner_add_right, inner_sub_left, real_inner_smul_left]
  change -(k * ‖v‖^2/(2*a)) ≤
    (⟪center,z⟫ + ⟪center,v⟫ - k*smoothedNorm a (z+v)) -
    (⟪center,z⟫ - k*smoothedNorm a z) -
    (⟪center,v⟫ - k/smoothedNorm a z * ⟪z,v⟫)
  dsimp [plane] at hineq
  simp only [div_eq_mul_inv] at hineq ⊢
  nlinarith

/-- A normalized contact at scale zero, on the good short-time observation
event, gives a near-boundary minimizer on each prescribed ray radius and a
large decrease at the original slope. All estimates retain the paper's
constants and dependence on the radius. -/
theorem ray_contact_observation
    {b : ℝ → Space d → Space d → ℝ} {P M R r δ T h β c L : ℝ}
    {p e y : Space d} (hM : 0 < M) (hr : 0 < r) (hδ : 0 < δ)
    (hδ1 : δ < 1/2) (hT : 0 < T) (hh : 0 < h) (_hβ : 0 < β)
    (hL : 0 < L) (hLR : L + M*T ≤ R)
    (hgap : r*M^2*h^2/(2*δ*T) < β*h)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ P)
    (hQ : ∀ ξ : Space d, ‖ξ - (p+r•e)‖ ≤ r-r*δ → ‖ξ‖ ≤ P)
    (hcontact : ContactAt b M P R (2*r*δ) c (p+(r*δ)•e) y)
    (hshort : ∀ z : Space d, ‖z‖ ≤ L → ∀ ξ : Space d,
      ‖ξ-(p+r•e)‖ ≤ r-r*δ → b h (y+z) ξ ≤ c-β) :
    ∃ z : Space d, L-M*h < ‖z‖ ∧ ‖z‖ ≤ L ∧
      ‖z‖ - plane e z ≤ δ*(4*‖z‖+T) ∧
      T*(b T (y+z) p-c) ≥
        -3*(r*δ)*(‖z‖+M*T) - (r*δ)*(‖z‖+T) := by
  let u := r*δ
  let a := δ*T
  let k := r-u
  let center := p+r•e
  have hu : 0 < u := mul_pos hr hδ
  have ha : 0 < a := mul_pos hδ hT
  have hk : 0 ≤ k := by dsimp [k,u]; nlinarith
  have hkR : k ≤ r := by dsimp [k]; linarith
  have hR : L ≤ R := by nlinarith [mul_pos hM hT]
  obtain ⟨w, hw0, hLip, hbase, htest⟩ := hcontact
  let F : Space d → ℝ := fun z => w z - rayPlane center k a z
  have hp0 : 0 ≤ P := (norm_nonneg p).trans hp
  have hwc : ContinuousOn w (Metric.closedBall 0 L) :=
    (contactLipschitz_continuousOn hp0 hLip).mono (Metric.closedBall_subset_closedBall hR)
  have hφc : Continuous (rayPlane center k a) := by
    unfold rayPlane smoothedNorm plane
    fun_prop
  have hc : ContinuousOn F (Metric.closedBall 0 L) := hwc.sub hφc.continuousOn
  have hzero : (0 : Space d) ∈ Metric.closedBall 0 L := by
    simp [Metric.mem_closedBall, hL.le]
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_closedBall (0 : Space d) L).exists_isMinOn ⟨0,hzero⟩ hc
  have hzL : ‖z‖ ≤ L := by simpa [Metric.mem_closedBall] using hz
  have hnear : L-M*h < ‖z‖ := by
    by_contra! hfar
    let ξ := rayMomentum center k a z
    have hξQ := rayMomentum_mem_ball (center := center) ha hk z
    have hξP : ‖ξ‖ ≤ P := hQ ξ hξQ
    obtain ⟨v, hv, htest'⟩ := htest ξ h z hξP hh (by linarith)
    have hball : ‖z+v‖ ≤ L := (norm_add_le _ _).trans (by linarith)
    have hcomp := hmin (show z+v ∈ Metric.closedBall 0 L by
      simpa [Metric.mem_closedBall] using hball)
    change w z - rayPlane center k a z ≤ w (z+v) - rayPlane center k a (z+v) at hcomp
    have hplane := rayPlane_tangent_lower (center := center) ha hk z v
    have hlow : b h (y+z) ξ ≤ c-β := hshort z hzL ξ hξQ
    have hstep : h*(b h (y+z) ξ-c) ≤ -β*h := by
      nlinarith [mul_le_mul_of_nonneg_left hlow hh.le]
    have hnorm : ‖v‖^2 ≤ (M*h)^2 := pow_le_pow_left₀ (norm_nonneg v) hv _
    have hnom : k*‖v‖^2 ≤ r*M^2*h^2 := by
      calc
        _ ≤ k*(M*h)^2 := mul_le_mul_of_nonneg_left hnorm hk
        _ ≤ r*(M*h)^2 := mul_le_mul_of_nonneg_right hkR (sq_nonneg _)
        _ = _ := by ring
    have herror : k*‖v‖^2/(2*a) < β*h := by
      calc
        _ ≤ r*M^2*h^2/(2*a) := div_le_div_of_nonneg_right hnom (by positivity)
        _ < β*h := by dsimp [a]; convert hgap using 2 <;> ring
    change w (z+v)-w z-plane (rayMomentum center k a z) v ≤ _ at htest'
    linarith
  have hbasep : ∀ ζ : Space d, ‖ζ‖ ≤ R → plane p ζ - 3*u*‖ζ‖ ≤ w ζ := by
    intro ζ hζ
    have hb := hbase ζ hζ
    have hinner : -‖ζ‖ ≤ plane e ζ := by
      have hh := abs_real_inner_le_norm e ζ
      rw [he, one_mul, ← show plane e ζ = ⟪e,ζ⟫ from rfl, abs_le] at hh
      exact hh.1
    change plane p ζ - 3*u*‖ζ‖ ≤ w ζ
    simp only [plane, inner_add_left, real_inner_smul_left] at hb
    dsimp [u] at *
    dsimp [plane] at *
    nlinarith [mul_le_mul_of_nonneg_left hinner hu.le]
  have hF0 : F 0 = k*a := by
    have hs0 : smoothedNorm a (0 : Space d) = a := by
      simp [smoothedNorm, Real.sqrt_sq, ha.le]
    simp [F, rayPlane, hw0, plane, hs0]
  have hFz : F z ≤ F 0 := hmin hzero
  rw [hF0] at hFz
  have hbound : w z - plane p z ≤ r*(plane e z - ‖z‖) + u*(‖z‖+T) := by
    change w z - rayPlane center k a z ≤ k*a at hFz
    have hnorm := mul_le_mul_of_nonneg_left (norm_le_smoothedNorm ha z) hk
    have hka : k*a ≤ u*T := by dsimp [a,u]; nlinarith [mul_le_mul_of_nonneg_right hkR ha.le]
    unfold rayPlane at hFz
    dsimp [center] at hFz
    simp only [plane, inner_add_left, real_inner_smul_left] at hFz
    dsimp [plane] at *
    dsimp [k] at *
    nlinarith
  have halign : ‖z‖ - plane e z ≤ δ*(4*‖z‖+T) := by
    have hb := hbasep z (hzL.trans hR)
    apply (le_of_mul_le_mul_left _ hr)
    dsimp [u] at *
    nlinarith
  have hbaseUpper : w z - plane p z ≤ u*(‖z‖+T) := by
    have hinner := real_inner_le_norm e z
    rw [he, one_mul, ← show plane e z = ⟪e,z⟫ from rfl] at hinner
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hinner)]
  obtain ⟨v, hv, htest'⟩ := htest p T z hp hT (by linarith)
  have hnorm : ‖z+v‖ ≤ ‖z‖ + M*T := (norm_add_le _ _).trans (by linarith)
  have hb := hbasep (z+v) (hnorm.trans (by linarith))
  have hmargin := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 3*u by positivity)
  have hplane : plane p (z+v) = plane p z + plane p v := by simp [plane, inner_add_right]
  rw [hplane] at hb
  refine ⟨z,hnear,hzL,halign,?_⟩
  dsimp [u] at *
  linarith

end FiniteRange.HJ
