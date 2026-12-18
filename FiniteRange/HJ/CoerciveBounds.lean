import FiniteRange.HJ.PerronTime
import FiniteRange.HJ.SpatialGauge
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

/-- The upper contact time derivative is bounded below by minus the time
Lipschitz constant. Only forward increments along the vertical line are
needed for the coercive estimate. -/
theorem upper_test_time_lower {u φ : SpaceTime d → ℝ} {z : SpaceTime d}
    {p : Space d} {r A : ℝ} (htime : ∀ h ≥ 0,
      |u (z.1, z.2 + h) - u z| ≤ A * h)
    (hφ : HasFDerivAt φ (jet p r) z)
    (hm : IsLocalMax (fun y => u y - φ y) z) : -A ≤ r := by
  let γ : ℝ → SpaceTime d := fun h => z + h • ((0,1) : SpaceTime d)
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : Continuous γ := by fun_prop
  have hφ' : HasDerivAt (fun h => φ (γ h)) r 0 := by
    simpa [γ, jet_apply, plane] using test_along_line hφ ((0,1) : SpaceTime d)
  let ψ : ℝ → ℝ := fun h => φ (γ h) + A*h
  have hd : HasDerivAt ψ (r + A) 0 := by
    have hh := hφ'.add ((hasDerivAt_id' (0 : ℝ)).const_mul A)
    rw [mul_one] at hh
    change HasDerivAt ψ (r + A) 0 at hh
    exact hh
  have hm' : IsLocalMax (fun h => u (γ h) - φ (γ h)) 0 := by
    rw [← hγ0] at hm
    exact hm.comp_continuous hγ.continuousAt
  have hloc : IsLocalMinOn ψ (Ici 0) 0 := by
    have he : ∀ᶠ h in 𝓝 (0 : ℝ), u (γ h) - φ (γ h) ≤ u (γ 0) - φ (γ 0) := hm'
    change ∀ᶠ h in 𝓝[Ici (0 : ℝ)] 0, ψ 0 ≤ ψ h
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hh0
    have hh0' : 0 ≤ h := hh0
    have hγeq : γ h = (z.1, z.2+h) := by apply Prod.ext <;> simp [γ]
    have habs := (abs_le.mp (htime h hh0')).1
    rw [hγ0, hγeq] at hh
    dsimp [ψ]
    rw [hγ0, hγeq, mul_zero, add_zero]
    linarith
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 :=
    mem_posTangentConeAt_of_segment_subset ((convex_Ici (𝕜 := ℝ) 0).segment_subset
      (by simp) (by simp))
  have hh := hloc.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt htangent
  have hineq : 0 ≤ r + A := by simpa using hh
  linarith

/-- Coercivity forbids large spatial upper test gradients once the time
Lipschitz constant has been obtained from Perron maximality. -/
theorem coercive_upper_test_bound {H : Hamiltonian d}
    {u : SpaceTime d → ℝ} {A L : ℝ}
    (hu : IsSubsolution H (positiveTime d) u)
    (htime : ∀ x s t, 0 < s → 0 < t → |u (x,s) - u (x,t)| ≤ A * |s-t|)
    (hcoer : ∀ p x, L ≤ ‖p‖ → A + 1 ≤ H p x) :
    ∀ z ∈ positiveTime d, ∀ φ p r, ContDiffAt ℝ 1 φ z →
      HasFDerivAt φ (jet p r) z → IsLocalMax (fun y => u y - φ y) z →
      ‖p‖ < L := by
  intro z hz φ p r hφ hd hm
  have ht : 0 < z.2 := hz.2
  have htl : ∀ h ≥ 0, |u (z.1,z.2+h) - u z| ≤ A*h := by
    intro h hh
    have h' := htime z.1 (z.2+h) z.2 (add_pos_of_pos_of_nonneg ht hh) ht
    simpa [abs_of_nonneg hh] using h'
  have hr := upper_test_time_lower htl hd hm
  have hi := hu.2 z hz φ hφ p r hd (hm.on _)
  by_contra! hge
  linarith [hcoer p z.1 hge]

/-- Test function used in D2 to convert the gradient exclusion to a
global spatial Lipschitz estimate. It is smooth when y≠x. -/
def spatialConeTest (x : Space d) (L t ε : ℝ) (z : SpaceTime d) : ℝ :=
  L * ‖z.1-x‖ + (z.2-t)^2 / ε

theorem spatialConeTest_contDiffAt {x : Space d} {L t ε : ℝ} {z : SpaceTime d}
    (hz : z.1 ≠ x) : ContDiffAt ℝ 1 (spatialConeTest x L t ε) z := by
  unfold spatialConeTest
  have hsp : ContDiffAt ℝ 1 (fun y : SpaceTime d => y.1-x) z := by fun_prop
  have hnorm := hsp.norm ℝ (sub_ne_zero.mpr hz)
  have htm : ContDiffAt ℝ 1 (fun y : SpaceTime d => (y.2-t)^2/ε) z := by fun_prop
  exact (contDiffAt_const.mul hnorm).add htm

theorem spatialConeTest_derivative {x : Space d} {L t ε : ℝ} {z : SpaceTime d}
    (hz : z.1 ≠ x) (hε : ε ≠ 0) :
    HasFDerivAt (spatialConeTest x L t ε)
      (jet ((L / ‖z.1-x‖) • (z.1-x)) (2*(z.2-t)/ε)) z := by
  have hsp : HasFDerivAt (fun y : SpaceTime d => y.1-x)
      (ContinuousLinearMap.fst ℝ (Space d) ℝ) z := hasFDerivAt_fst.sub_const x
  have ht : HasFDerivAt (fun y : SpaceTime d => y.2-t)
      (ContinuousLinearMap.snd ℝ (Space d) ℝ) z := hasFDerivAt_snd.sub_const t
  have hpos : 0 < ‖z.1-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hnorm := hsp.norm_sq.sqrt (pow_ne_zero _ hpos.ne')
  have hn : HasFDerivAt (fun y : SpaceTime d => ‖y.1-x‖)
      ((1/(2*‖z.1-x‖)) • (2 • (innerSL ℝ (z.1-x)).comp
        (ContinuousLinearMap.fst ℝ (Space d) ℝ))) z := by
    simpa only [Real.sqrt_sq, norm_nonneg] using hnorm
  have hd := (hn.const_mul L).add ((ht.pow 2).mul_const ε⁻¹)
  have hdfun : (fun y : SpaceTime d => L * ‖y.1-x‖ + (y.2-t)^2 / ε) =
      (fun y : SpaceTime d => L * ‖y.1-x‖) + (fun y : SpaceTime d => (y.2-t)^2 * ε⁻¹) := by
    funext y
    simp only [Pi.add_apply, div_eq_mul_inv]
  change HasFDerivAt (fun y : SpaceTime d => L * ‖y.1-x‖ + (y.2-t)^2 / ε) _ z
  rw [hdfun]
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp [jet_apply, plane, real_inner_smul_left, inner_sub_left, smul_eq_mul]
  field_simp [hpos.ne', hε]

/-- The manuscript's joint space-time maximization. From the time modulus,
linear growth barriers, and excluded norm-L upper tests, the entire time
slice is L-Lipschitz without a spatial regularity assumption. -/
theorem spatial_bound_from_upper_tests {u : SpaceTime d → ℝ} {g : Space d → ℝ}
    {A P L : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P) (hL : P < L)
    (hg : SpatialLipschitz P g)
    (hu : UpperSemicontinuousOn u (positiveTime d))
    (hbar : ∀ x t, 0 < t → g x - A*t ≤ u (x,t) ∧ u (x,t) ≤ g x + A*t)
    (htime : ∀ x s t, 0 < s → 0 < t → |u (x,s) - u (x,t)| ≤ A*|s-t|)
    (hgrad : ∀ z ∈ positiveTime d, ∀ φ p r, ContDiffAt ℝ 1 φ z →
      HasFDerivAt φ (jet p r) z → IsLocalMax (fun y => u y - φ y) z →
      ‖p‖ < L) :
    ∀ t > 0, SpatialLipschitz L (fun x => u (x,t)) := by
  have hL0 : 0 < L := hP.trans_lt hL
  intro t ht
  have hle : ∀ x y : Space d, u (y,t) - u (x,t) ≤ L * ‖y-x‖ := by
    intro x y
    by_contra! hbad
    let gap := u (y,t) - u (x,t) - L*‖y-x‖
    have hgap : 0 < gap := by dsimp [gap]; linarith
    let ε := min (t/(4*(A+1))) (gap/(2*(A+1)^2))
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hε1 := min_le_left (t/(4*(A+1))) (gap/(2*(A+1)^2))
    have hε2 := min_le_right (t/(4*(A+1))) (gap/(2*(A+1)^2))
    have hAe : A*ε < t/2 := by
      have hh := (le_div_iff₀ (show 0 < 4*(A+1) by positivity)).mp hε1
      nlinarith
    have hA2e : A^2*ε < gap := by
      have hh := (le_div_iff₀ (show 0 < 2*(A+1)^2 by positivity)).mp hε2
      nlinarith [mul_nonneg hA hε.le]
    let R := max (‖y-x‖+1) ((3*A*t+1)/(L-P)+1)
    have hR : 0 ≤ R := (by positivity : 0 ≤ ‖y-x‖+1).trans (le_max_left _ _)
    have hRmargin : 3*A*t < (L-P)*R := by
      have hh : (3*A*t+1)/(L-P) ≤ R :=
        (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
      have hh' := (div_le_iff₀ (sub_pos.mpr hL)).mp hh
      nlinarith
    let K : Set (SpaceTime d) := Metric.closedBall x R ×ˢ Icc (t/2) (3*t/2)
    have hK : IsCompact K := (isCompact_closedBall x R).prod isCompact_Icc
    have hKD : K ⊆ positiveTime d := by
      intro a ha
      exact ⟨Set.mem_univ _, (by positivity : 0 < t/2).trans_le ha.2.1⟩
    have hyt : (y,t) ∈ K := by
      refine ⟨?_, by constructor <;> linarith⟩
      have hh : ‖y-x‖ ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
      simpa [Metric.mem_closedBall, dist_eq_norm] using hh
    have hxt : (x,t) ∈ K := ⟨by simpa [Metric.mem_closedBall] using hR,
      by constructor <;> linarith⟩
    let F : SpaceTime d → ℝ := fun z => u z - spatialConeTest x L t ε z
    have hcont : Continuous (spatialConeTest x L t ε) := by unfold spatialConeTest; fun_prop
    have hsc' := (hu.mono hKD).add hcont.neg.continuousOn.upperSemicontinuousOn
    change UpperSemicontinuousOn (fun z => u z + -spatialConeTest x L t ε z) K at hsc'
    have hsc : UpperSemicontinuousOn F K := by simpa only [F, sub_eq_add_neg] using hsc'
    obtain ⟨z, hz, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨(x,t), hxt⟩ hK hsc
    have hZt : 0 < z.2 := (by positivity : 0 < t/2).trans_le hz.2.1
    have hFz : u (x,t) + gap ≤ F z := by
      have hh := hmax hyt
      change u (y,t) - spatialConeTest x L t ε (y,t) ≤ F z at hh
      simp [spatialConeTest] at hh
      dsimp [gap]
      linarith
    have hzn : ‖z.1-x‖ < R := by
      have hzle : ‖z.1-x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.1
      by_contra! hge
      have heq := le_antisymm hzle hge
      have hgxy := (abs_le.mp (hg z.1 x)).2
      have hut := (hbar z.1 z.2 hZt).2
      have hlt := (hbar x t ht).1
      have hpen : 0 ≤ (z.2-t)^2/ε := by positivity
      change u (x,t)+gap ≤ u z - (L*‖z.1-x‖ + (z.2-t)^2/ε) at hFz
      change u z ≤ g z.1 + A*z.2 at hut
      have htimeZ : z.2 ≤ 3*t/2 := hz.2.2
      have hcenter : (x,z.2) ∈ K := ⟨by simpa [Metric.mem_closedBall] using hR, hz.2⟩
      have hh := hmax hcenter
      have hlow := (hbar x z.2 hZt).1
      change u (x,z.2) - (L*‖x-x‖ + (z.2-t)^2/ε) ≤
        u z - (L*‖z.1-x‖ + (z.2-t)^2/ε) at hh
      simp only [sub_self, norm_zero, mul_zero, zero_add] at hh
      have hsp : (L-P)*R ≤ 2*A*z.2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left htimeZ hA]
    have htimeclose : |z.2-t| ≤ A*ε := by
      have hzspace : (z.1,t) ∈ K := ⟨hz.1, by constructor <;> linarith⟩
      have hh := hmax hzspace
      change u (z.1,t) - (L*‖z.1-x‖ + (t-t)^2/ε) ≤
        u z - (L*‖z.1-x‖ + (z.2-t)^2/ε) at hh
      simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_div, add_zero] at hh
      have ht' := (abs_le.mp (htime z.1 z.2 t hZt ht)).2
      change u z - u (z.1,t) ≤ A*|z.2-t| at ht'
      have hineq : (z.2-t)^2/ε ≤ A*|z.2-t| := by linarith
      have hsq := (div_le_iff₀ hε).mp hineq
      rw [← sq_abs] at hsq
      by_contra! hge
      have habs : 0 < |z.2-t| := (mul_nonneg hA hε.le).trans_lt hge
      nlinarith [mul_pos habs (sub_pos.mpr hge)]
    have hzt1 : t/2 < z.2 := by linarith [(abs_le.mp htimeclose).1]
    have hzt2 : z.2 < 3*t/2 := by linarith [(abs_le.mp htimeclose).2]
    have hzne : z.1 ≠ x := by
      intro heq
      have hzpair : z = (x,z.2) := Prod.ext heq rfl
      have htb := (abs_le.mp (htime x z.2 t hZt ht)).2
      have hpen : 0 ≤ (z.2-t)^2/ε := by positivity
      have hb := mul_le_mul_of_nonneg_left htimeclose hA
      change u (x,t)+gap ≤ u z - (L*‖z.1-x‖ + (z.2-t)^2/ε) at hFz
      rw [heq, sub_self, norm_zero, mul_zero, zero_add, hzpair] at hFz
      nlinarith
    let Kopen : Set (SpaceTime d) := Metric.ball x R ×ˢ Ioo (t/2) (3*t/2)
    have hKo : IsOpen Kopen := Metric.isOpen_ball.prod isOpen_Ioo
    have hzopen : z ∈ Kopen := ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hzn, hzt1,hzt2⟩
    have hKne : K ∈ 𝓝 z := mem_of_superset (hKo.mem_nhds hzopen)
      (fun a ha => ⟨Metric.ball_subset_closedBall ha.1, ha.2.1.le, ha.2.2.le⟩)
    have hm : IsLocalMax F z := hmax.localize.isLocalMax hKne
    have hd := spatialConeTest_derivative (L := L) (t := t) hzne hε.ne'
    have hp := hgrad z (hKD hz) _ _ _ (spatialConeTest_contDiffAt hzne) hd hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hL0.le (norm_nonneg _)),
      div_mul_cancel₀ L (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzne))] at hp
    exact (lt_irrefl L) hp
  intro x y
  rw [abs_sub_le_iff]
  exact ⟨hle y x, by simpa only [norm_sub_rev] using hle x y⟩

end FiniteRange.HJ
