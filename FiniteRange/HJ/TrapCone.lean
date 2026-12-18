import FiniteRange.HJ.TestBounds
import FiniteRange.HJ.TrapProfile

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

/-- The two exact cones in C2 have a signed radial slope and a fixed time
slope. -/
def trapCone (center : Space d) (a e k : ℝ) (z : SpaceTime d) : ℝ :=
  a + e * ‖z.1 - center‖ + k * z.2

theorem trapCone_slice_lipschitz (center : Space d) (a e k t : ℝ) :
    SpatialLipschitz |e| (fun x => trapCone center a e k (x, t)) := by
  intro x y
  change |a + e * ‖x - center‖ + k * t -
    (a + e * ‖y - center‖ + k * t)| ≤ _
  rw [show a + e * ‖x - center‖ + k * t -
    (a + e * ‖y - center‖ + k * t) =
      e * (‖x - center‖ - ‖y - center‖) by ring, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg e)
  have h := abs_norm_sub_norm_le (x - center) (y - center)
  rw [show x - center - (y - center) = x - y by abel] at h
  exact h

/-- Off the axis, a radial cone forces the exact norm of any contact momentum.
Use the linear behavior on the radial line, so no differentiability at the
vertex of a norm is needed. -/
theorem trapCone_test_norm_ge {center : Space d} {a e k : ℝ}
    {z : SpaceTime d} {φ : SpaceTime d → ℝ} {p : Space d} {r : ℝ}
    (hz : z.1 ≠ center) (hφ : HasFDerivAt φ (jet p r) z)
    (hm : IsLocalExtr (fun w => trapCone center a e k w - φ w) z) :
    |e| ≤ ‖p‖ := by
  let v : SpaceTime d := (z.1 - center, 0)
  let γ : ℝ → SpaceTime d := fun h => z + h • v
  have hγ0 : γ 0 = z := by simp [γ]
  have hγc : Continuous γ := by fun_prop
  have hφ' : HasDerivAt (fun h : ℝ => φ (γ h)) (plane p (z.1 - center)) 0 := by
    simpa [γ, v, jet_apply] using test_along_line hφ v
  have he : (fun h : ℝ => trapCone center a e k (γ h)) =ᶠ[𝓝 0]
      fun h => trapCone center a e k z + (e * ‖z.1 - center‖) * h := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with h hh
    have hh0 : -1 < h := hh
    have hh' : 0 ≤ 1 + h := by linarith
    have hsp : (γ h).1 - center = (1 + h) • (z.1 - center) := by
      change z.1 + h • (z.1 - center) - center = _
      rw [add_smul, one_smul]
      abel
    have htm : (γ h).2 = z.2 := by simp [γ, v]
    simp only [trapCone, hsp, htm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh']
    ring
  have hm' : IsLocalExtr (fun h : ℝ => trapCone center a e k (γ h) - φ (γ h)) 0 := by
    rw [← hγ0] at hm
    exact hm.comp_continuous hγc.continuousAt
  have hfe : (fun h : ℝ => trapCone center a e k (γ h) - φ (γ h)) =ᶠ[𝓝 0]
      fun h => trapCone center a e k z + (e * ‖z.1 - center‖) * h - φ (γ h) :=
    he.sub (Filter.EventuallyEq.refl _ _)
  have hloc := (Filter.EventuallyEq.isLocalExtr_iff hfe).mp hm'
  have hd : HasDerivAt
      (fun h : ℝ => trapCone center a e k z + (e * ‖z.1 - center‖) * h - φ (γ h))
      (e * ‖z.1 - center‖ - plane p (z.1 - center)) 0 := by
    have htmp := (((hasDerivAt_id' (0 : ℝ)).const_mul (e * ‖z.1 - center‖)).const_add
      (trapCone center a e k z)).sub hφ'
    rw [mul_one] at htmp
    change HasDerivAt _ _ 0 at htmp
    exact htmp
  have hzero := hloc.deriv_eq_zero
  rw [hd.deriv] at hzero
  have hpos : 0 < ‖z.1 - center‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hinner : plane p (z.1 - center) = e * ‖z.1 - center‖ := by linarith
  have hb := abs_real_inner_le_norm p (z.1 - center)
  rw [← show plane p (z.1 - center) = ⟪p, z.1 - center⟫ from rfl,
    hinner, abs_mul, abs_of_nonneg hpos.le] at hb
  exact le_of_mul_le_mul_right hb hpos

/-- C2's exact viscosity cone whenever the coefficient agrees at the radial
slope away from the center and on the momentum ball at the center. -/
theorem trapCone_solution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    (hD : IsOpen D) (center : Space d) (a e c : ℝ)
    (haway : ∀ z ∈ D, z.1 ≠ center → ∀ p, ‖p‖ = |e| → H p z.1 = c)
    (hat : ∀ z ∈ D, z.1 = center → ∀ p, ‖p‖ ≤ |e| → H p z.1 = c) :
    IsViscositySolution H D (trapCone center a e (-c)) := by
  have hc : Continuous (trapCone center a e (-c)) := by
    unfold trapCone
    fun_prop
  have htest : ∀ z ∈ D, ∀ φ p r,
      HasFDerivAt φ (jet p r) z →
      IsLocalExtr (fun w => trapCone center a e (-c) w - φ w) z →
      r + H p z.1 = 0 := by
    intro z hz φ p r hφ hm
    have hr : r = -c := affine_time_test (g := fun x => a + e * ‖x - center‖) hφ hm
    have hp : ‖p‖ ≤ |e| := by
      rcases hm with hm | hm
      · exact lower_test_spatial_norm (abs_nonneg _) (trapCone_slice_lipschitz center a e (-c) z.2) hφ hm
      · exact upper_test_spatial_norm (abs_nonneg _) (trapCone_slice_lipschitz center a e (-c) z.2) hφ hm
    by_cases hcenter : z.1 = center
    · rw [hr, hat z hz hcenter p hp, neg_add_cancel]
    · have hge := trapCone_test_norm_ge hcenter hφ hm
      rw [hr, haway z hz hcenter p (le_antisymm hp hge), neg_add_cancel]
  refine ⟨hc.continuousOn, ⟨hc.continuousOn.upperSemicontinuousOn, ?_⟩,
    ⟨hc.continuousOn.lowerSemicontinuousOn, ?_⟩⟩
  · intro z hz φ _ p r hφ hm
    exact (htest z hz φ p r hφ (Or.inr (hm.isLocalMax (hD.mem_nhds hz)))).le
  · intro z hz φ _ p r hφ hm
    exact (htest z hz φ p r hφ (Or.inl (hm.isLocalMin (hD.mem_nhds hz)))).ge

/-- C2, the estimate obtained from the two cone comparisons at the
observation point. The bound is uniform for all admissible initial data. -/
theorem cone_sandwich_error {f : Space d → ℝ} {x z : Space d}
    {P m c s D u : ℝ} (hP : 0 ≤ P) (hm : 0 ≤ m)
    (hf : SpatialLipschitz P f) (hz : ‖x - z‖ ≤ D)
    (hl : f z - c * s - m * ‖x - z‖ ≤ u)
    (hu : u ≤ f z - c * s + m * ‖x - z‖) :
    |u - f x + c * s| ≤ (m + P) * D := by
  have hdist : 0 ≤ ‖x - z‖ := norm_nonneg _
  have hx := abs_le.mp (hf x z)
  have hmul' : (m + P) * ‖x - z‖ ≤ (m + P) * D :=
    mul_le_mul_of_nonneg_left hz (add_nonneg hm hP)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end FiniteRange.HJ
