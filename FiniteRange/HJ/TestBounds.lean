import FiniteRange.HJ.Affine
import FiniteRange.HJ.Viscosity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

/-- The derivative of the test along a straight line through its contact. -/
theorem test_along_line {φ : SpaceTime d → ℝ} {p : Space d} {r : ℝ}
    {z : SpaceTime d} (hφ : HasFDerivAt φ (jet p r) z) (v : SpaceTime d) :
    HasDerivAt (fun h : ℝ => φ (z + h • v)) (jet p r v) 0 := by
  have hγ : HasDerivAt (fun h : ℝ => z + h • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  exact hφ.comp_hasDerivAt_of_eq 0 hγ (by simp)

/-- Every upper test of a function with a spatial Lipschitz bound has momentum
of norm at most that bound. Only the time slice at the test point is used. -/
theorem upper_test_spatial_norm_local {u φ : SpaceTime d → ℝ} {p : Space d}
    {r L : ℝ} {z : SpaceTime d} (hL : 0 ≤ L)
    (hLip : ∀ᶠ y : Space d in 𝓝 z.1,
      |u (z.1,z.2) - u (y,z.2)| ≤ L*‖z.1-y‖)
    (hφ : HasFDerivAt φ (jet p r) z) (hm : IsLocalMax (fun y => u y - φ y) z) :
    ‖p‖ ≤ L := by
  let v : SpaceTime d := (-p, 0)
  let γ : ℝ → SpaceTime d := fun h => z + h • v
  have hγ0 : γ 0 = z := by simp [γ]
  have hγcont : Continuous γ := by fun_prop
  have hm' : IsLocalMax (fun h : ℝ => u (γ h) - φ (γ h)) 0 := by
    rw [← hγ0] at hm
    exact hm.comp_continuous hγcont.continuousAt
  have hφ' : HasDerivAt (fun h : ℝ => φ (γ h)) (-‖p‖ ^ 2) 0 := by
    simpa [γ, v, jet_apply, plane, real_inner_self_eq_norm_sq] using test_along_line hφ v
  let ψ : ℝ → ℝ := fun h => φ (γ h) + (L * ‖p‖) * h
  have hψ : HasDerivAt ψ (-‖p‖ ^ 2 + L * ‖p‖) 0 := by
    have htmp := hφ'.add ((hasDerivAt_id' (0 : ℝ)).const_mul (L * ‖p‖))
    rw [mul_one] at htmp
    change HasDerivAt ψ (-‖p‖ ^ 2 + L * ‖p‖) 0 at htmp
    exact htmp
  have hmψ : IsLocalMinOn ψ (Ici 0) 0 := by
    change ∀ᶠ h in 𝓝[Ici (0 : ℝ)] 0, ψ 0 ≤ ψ h
    have hloc : ∀ᶠ h in 𝓝 (0 : ℝ), u (γ h) - φ (γ h) ≤ u (γ 0) - φ (γ 0) := hm'
    have hcont : Continuous (fun h : ℝ => z.1 + h • (-p)) := by fun_prop
    have htend : Tendsto (fun h : ℝ => z.1 + h • (-p)) (𝓝 0) (𝓝 z.1) := by
      have hc₀ : ContinuousAt (fun h : ℝ => z.1 + h • (-p)) 0 := hcont.continuousAt
      simpa only [zero_smul,add_zero] using hc₀.tendsto
    filter_upwards [hloc.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (htend.eventually hLip).filter_mono nhdsWithin_le_nhds] with h hh hh0 hLip'
    have hh0' : 0 ≤ h := hh0
    have he : ‖z.1 - (z.1 + h • (-p))‖ = h * ‖p‖ := by
      rw [show z.1 - (z.1 + h • (-p)) = -(h • (-p)) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hh0', norm_neg]
    rw [he] at hLip'
    have hLip'' := le_abs_self (u (z.1, z.2) - u (z.1 + h • (-p), z.2))
    change |u (z.1, z.2) - u (z.1 + h • (-p), z.2)| ≤ _ at hLip'
    have hγeq : γ h = (z.1 + h • (-p), z.2) := by
      apply Prod.ext <;> simp [γ, v]
    rw [hγ0, hγeq] at hh
    simp only [ψ, hγ0, mul_zero, add_zero, hγeq]
    have hzpair : (z.1, z.2) = z := Prod.eta z
    rw [hzpair] at hLip' hLip''
    nlinarith
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 :=
    mem_posTangentConeAt_of_segment_subset ((convex_Ici (𝕜 := ℝ) 0).segment_subset
      (by simp) (by simp))
  have hineq := hmψ.hasFDerivWithinAt_nonneg hψ.hasFDerivAt.hasFDerivWithinAt htangent
  have hineq' : 0 ≤ -‖p‖ ^ 2 + L * ‖p‖ := by simpa using hineq
  by_contra! h
  have hp : 0 < ‖p‖ := hL.trans_lt h
  nlinarith [mul_pos hp (sub_pos.mpr h)]

theorem upper_test_spatial_norm {u φ : SpaceTime d → ℝ} {p : Space d}
    {r L : ℝ} {z : SpaceTime d} (hL : 0 ≤ L)
    (hLip : SpatialLipschitz L (fun x => u (x, z.2)))
    (hφ : HasFDerivAt φ (jet p r) z) (hm : IsLocalMax (fun y => u y - φ y) z) :
    ‖p‖ ≤ L :=
  upper_test_spatial_norm_local hL (Eventually.of_forall (hLip z.1)) hφ hm

/-- Negation switches lower and upper tests, preserving the norm bound. -/
theorem lower_test_spatial_norm_local {u φ : SpaceTime d → ℝ} {p : Space d}
    {r L : ℝ} {z : SpaceTime d} (hL : 0 ≤ L)
    (hLip : ∀ᶠ y : Space d in 𝓝 z.1,
      |u (z.1,z.2) - u (y,z.2)| ≤ L*‖z.1-y‖)
    (hφ : HasFDerivAt φ (jet p r) z) (hm : IsLocalMin (fun y => u y - φ y) z) :
    ‖p‖ ≤ L := by
  have hjet : -(jet p r) = jet (-p) (-r) := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [neg_apply, jet_apply, plane, inner_neg_left]
    ring
  have hφ' := hφ.neg
  rw [hjet] at hφ'
  have hLip' : ∀ᶠ y : Space d in 𝓝 z.1,
      |-u (z.1,z.2) - -u (y,z.2)| ≤ L*‖z.1-y‖ := by
    filter_upwards [hLip] with y hy
    rw [show -u (z.1,z.2) - -u (y,z.2) = -(u (z.1,z.2) - u (y,z.2)) by ring,abs_neg]
    exact hy
  have hm' : IsLocalMax (fun y => -u y - (-φ y)) z := by
    rw [show (fun y => -u y - (-φ y)) = (fun y => -(u y - φ y)) by
      funext y; ring]
    exact hm.neg
  have h := upper_test_spatial_norm_local hL hLip' hφ' hm'
  simpa using h

theorem lower_test_spatial_norm {u φ : SpaceTime d → ℝ} {p : Space d}
    {r L : ℝ} {z : SpaceTime d} (hL : 0 ≤ L)
    (hLip : SpatialLipschitz L (fun x => u (x, z.2)))
    (hφ : HasFDerivAt φ (jet p r) z) (hm : IsLocalMin (fun y => u y - φ y) z) :
    ‖p‖ ≤ L :=
  lower_test_spatial_norm_local hL (Eventually.of_forall (hLip z.1)) hφ hm

/-- The temporal derivative at a contact is the temporal slope when the
function is affine in time. -/
theorem affine_time_test {g : Space d → ℝ} {φ : SpaceTime d → ℝ}
    {p : Space d} {a r : ℝ} {z : SpaceTime d} (hφ : HasFDerivAt φ (jet p r) z)
    (hm : IsLocalExtr (fun y => g y.1 + a * y.2 - φ y) z) : r = a := by
  let γ : ℝ → SpaceTime d := fun h => z + h • ((0, 1) : SpaceTime d)
  have hγ0 : γ 0 = z := by simp [γ]
  have hc : Continuous γ := by fun_prop
  have hφ' : HasDerivAt (fun h : ℝ => φ (γ h)) r 0 := by
    simpa [γ, jet_apply, plane] using test_along_line hφ ((0, 1) : SpaceTime d)
  have he : (fun h : ℝ => (g (γ h).1 + a * (γ h).2 - φ (γ h))) =
      fun h => g z.1 + a * z.2 + a * h - φ (γ h) := by
    funext h
    simp [γ]
    ring
  have hd : HasDerivAt (fun h : ℝ => g z.1 + a * z.2 + a * h - φ (γ h)) (a - r) 0 :=
    by
      have htmp := (((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add
        (g z.1 + a * z.2)).sub hφ'
      rw [mul_one] at htmp
      change HasDerivAt (fun h : ℝ => g z.1 + a * z.2 + a * h - φ (γ h)) (a - r) 0 at htmp
      exact htmp
  rw [← hγ0] at hm
  have hm' := hm.comp_continuous hc.continuousAt
  change IsLocalExtr (fun h : ℝ => g (γ h).1 + a * (γ h).2 - φ (γ h)) 0 at hm'
  rw [he] at hm'
  have hzero := hm'.deriv_eq_zero
  rw [hd.deriv] at hzero
  linarith

/-- D2: the lower time barrier for arbitrary Lipschitz data. -/
theorem time_lower_barrier {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {g : Space d → ℝ} {P A : ℝ} (hD : IsOpen D) (hP : 0 ≤ P)
    (hg : SpatialLipschitz P g)
    (hH : ∀ p x, ‖p‖ ≤ P → H p x ≤ A) :
    IsSubsolution H D (fun z => g z.1 - A * z.2) := by
  have hc := (spatialLipschitz_uniformContinuous hP hg).continuous
  have hcu : Continuous (fun z : SpaceTime d => g z.1 - A * z.2) :=
    (hc.comp continuous_fst).sub (continuous_const.mul continuous_snd)
  refine ⟨hcu.continuousOn.upperSemicontinuousOn, ?_⟩
  intro z hz φ _ p r hφ hm
  have hm' := hm.isLocalMax (hD.mem_nhds hz)
  have hl : SpatialLipschitz P (fun x => g x - A * z.2) := by
    simpa only [sub_eq_add_neg] using spatialLipschitz_add_const hg (-(A * z.2))
  have hp := upper_test_spatial_norm hP hl hφ hm'
  have hr : r = -A := affine_time_test hφ (by
    right
    rw [show (fun y : SpaceTime d => g y.1 + (-A) * y.2 - φ y) =
      (fun y => g y.1 - A * y.2 - φ y) by funext y; ring]
    exact hm')
  rw [hr]
  linarith [hH p z.1 hp]

/-- D2: the upper time barrier for arbitrary Lipschitz data. -/
theorem time_upper_barrier {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {g : Space d → ℝ} {P A : ℝ} (hD : IsOpen D) (hP : 0 ≤ P)
    (hg : SpatialLipschitz P g)
    (hH : ∀ p x, ‖p‖ ≤ P → -A ≤ H p x) :
    IsSupersolution H D (fun z => g z.1 + A * z.2) := by
  have hc := (spatialLipschitz_uniformContinuous hP hg).continuous
  have hcu : Continuous (fun z : SpaceTime d => g z.1 + A * z.2) :=
    (hc.comp continuous_fst).add (continuous_const.mul continuous_snd)
  refine ⟨hcu.continuousOn.lowerSemicontinuousOn, ?_⟩
  intro z hz φ _ p r hφ hm
  have hm' := hm.isLocalMin (hD.mem_nhds hz)
  have hp := lower_test_spatial_norm hP (spatialLipschitz_add_const hg (A * z.2)) hφ hm'
  have hr : r = A := affine_time_test hφ (Or.inl hm')
  rw [hr]
  linarith [hH p z.1 hp]

end FiniteRange.HJ
