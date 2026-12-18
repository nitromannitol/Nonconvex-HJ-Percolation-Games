import FiniteRange.HJ.TrapCoerciveProfile
import FiniteRange.HJ.TrapStationary
import FiniteRange.HJ.CauchyFamily
import FiniteRange.HJ.TrapApplication

noncomputable section

namespace FiniteRange.HJ

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def augmentTrap (H : Hamiltonian d) : Hamiltonian d := fun p x => H p x+radialCoercive p

theorem augmentTrap_measurable (d : ℕ) : Measurable (augmentTrap (d := d)) := by
  apply measurable_pi_lambda
  intro p
  apply measurable_pi_lambda
  intro x
  have hm : Measurable (fun H : Hamiltonian d => H p) := measurable_pi_apply p
  exact ((measurable_pi_apply x).comp hm).add measurable_const

omit [MeasurableSpace Ω] in
theorem augmentTrap_sigma_le (H : Ω → Hamiltonian d) (E : Set (Space d)) :
    restrictionSigma (fun ω => augmentTrap (H ω)) E ≤ restrictionSigma H E := by
  apply iSup_le
  intro p
  apply iSup_le
  intro x
  rw [← measurable_iff_comap_le]
  exact (measurable_restriction_eval H p x.property).add measurable_const

omit [IsProbabilityMeasure μ] in
theorem augmentTrap_stationary {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H)
    (hs : Stationary μ H) : Stationary μ (fun ω => augmentTrap (H ω)) := by
  intro a
  have hm : Measurable (fun ω p x => H ω p (x+a)) :=
    measurable_pi_lambda _ fun p => measurable_pi_lambda _ fun x =>
      (measurable_pi_apply (x+a)).comp ((measurable_pi_apply p).comp hH.1)
  have he := congrArg (Measure.map (augmentTrap (d := d))) (hs a)
  rw [Measure.map_map (augmentTrap_measurable d) hm,Measure.map_map (augmentTrap_measurable d) hH.1] at he
  exact he

omit [IsProbabilityMeasure μ] in
theorem augmentTrap_finiteRange {H : Ω → Hamiltonian d} (h : FiniteRangeDependence μ H) :
    FiniteRangeDependence μ (fun ω => augmentTrap (H ω)) := by
  obtain ⟨ρ,hρ,hd⟩ := h
  refine ⟨ρ,hρ,?_⟩
  intro E F hE hF hsep
  have hi := hd E F hE hF hsep
  rw [Indep_iff] at hi ⊢
  intro A B hA hB
  exact hi A B (augmentTrap_sigma_le H E _ hA) (augmentTrap_sigma_le H F _ hB)

omit [IsProbabilityMeasure μ] in
theorem coerciveTrap_standing (K : TrapKernel d) {intensity : ℕ → ℝ}
    (Q : TrapPoissonLaw (d := d) μ intensity) :
    StandingHypotheses μ (fun ω => coerciveTrap K (Q.points ω)) ∧
      ∀ P ≥ 1, MomentumBound (fun ω => coerciveTrap K (Q.points ω)) P (P+1) := by
  obtain ⟨Cp,Cx,hLip⟩ := coerciveTrap_global_moduli K
  have hH := trap_continuousRandomField Q K
  refine ⟨⟨⟨(augmentTrap_measurable d).comp hH.1,
      fun ω => (coerciveTrap_contDiff K (Q.locallyBounded ω)).continuous⟩,
    ?_,?_,augmentTrap_stationary hH (trap_field_stationary Q K),
      augmentTrap_finiteRange (trap_field_finiteRange Q K)⟩,?_⟩
  · intro P hP
    refine ⟨Cp,Cp.property,linearModulus Cx Cx.property,?_,?_⟩
    · intro ω x p q hp hq
      have hh := ((hLip _ (Q.locallyBounded ω)).1 x).dist_le_mul p q
      rw [Real.dist_eq,dist_eq_norm] at hh
      exact hh
    · intro ω x y p hp
      have hh := ((hLip _ (Q.locallyBounded ω)).2 p).dist_le_mul x y
      rw [Real.dist_eq,dist_eq_norm] at hh
      exact hh
  · intro b
    refine ⟨max 0 (b+5),le_max_left _ _,?_⟩
    intro ω p x hp
    exact (by have := (le_max_right 0 (b+5)).trans hp; linarith :
      b ≤ ‖p‖-5).trans (coerciveTrap_lower K (Q.locallyBounded ω) p x)
  · intro P hP ω p x hp
    have ht := trapHamiltonian_range K (Q.locallyBounded ω) p x
    have hnonneg := radialPenalty_nonneg ‖p‖
    have h := radialPenalty_lipschitz.dist_le_mul ‖p‖ 0
    rw [Real.dist_eq,radialPenalty_zero (by norm_num : (0:ℝ) ≤ 4),sub_zero,
      abs_of_nonneg hnonneg,Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] at h
    unfold coerciveTrap radialCoercive
    rw [abs_of_nonneg (add_nonneg ht.1 hnonneg)]
    simpa [add_comm (1:ℝ) P] using (add_le_add ht.2 (show radialPenalty ‖p‖ ≤ P from
      (by simpa using h : radialPenalty ‖p‖ ≤ ‖p‖).trans hp))

theorem coerciveTrap_comparison_moduli (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) :
    UniformSpatialContinuityOn (coerciveTrap K ξ) Set.univ ∧
    UniformMomentumContinuityOn (coerciveTrap K ξ) Set.univ := by
  obtain ⟨Cp,Cx,hL⟩ := coerciveTrap_global_moduli K
  obtain ⟨hp,hx⟩ := hL ξ hξ
  constructor
  · intro η hη
    refine ⟨η/((Cx:ℝ)+1),by positivity,?_⟩
    intro p _ x y hd
    have hh := (hx p).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at hh
    have hδ := (lt_div_iff₀ (show 0 < (Cx:ℝ)+1 by positivity)).mp hd
    exact hh.trans (by nlinarith [norm_nonneg (x-y)])
  · intro η hη
    refine ⟨η/((Cp:ℝ)+1),by positivity,?_⟩
    intro x p q _ _ hd
    have hh := (hp x).dist_le_mul p q
    rw [Real.dist_eq,dist_eq_norm] at hh
    have hδ := (le_div_iff₀ (show 0 < (Cp:ℝ)+1 by positivity)).mp hd
    exact hh.trans (by nlinarith [norm_nonneg (p-q)])

/-- Type 3 imposes the same cone bounds under the coercive addition,
because exactly the momentum ball of radius three is used. -/
theorem coerciveTrap_error3 (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) {S : Evolution d}
    (hS : SolvesCauchy (coerciveTrap K ξ) S)
    {z : Space d} (hz : z ∈ ξ 3) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (hDT : D ≤ t/2)
    (hd : ‖z‖ ≤ D) (hhigh : ∀ j > 3, ξ j = ∅) :
    |S t (plane (0 : Space d)) 0+t| ≤ 3*D := by
  have hhigh' : ∀ j > 3, ∀ w ∈ ξ j, t+1 ≤ ‖w-(0:Space d)‖ := by
    intro j hj w hw
    rw [hhigh j hj] at hw
    exact hw.elim
  obtain ⟨hx,hp⟩ := coerciveTrap_comparison_moduli K hξ
  have hcomparison : CylinderOrder (coerciveTrap K ξ) :=
    cylinder_comparison_uniform _ (fun η hη => by
      obtain ⟨δ,hδ,hmod⟩ := hx η hη
      exact ⟨δ,hδ,fun p x y => hmod p (Set.mem_univ _) x y⟩)
  have hplane : SpatialLipschitz 0 (plane (0 : Space d)) := plane_lipschitz (by simp)
  have haway : ∀ y ∈ Metric.ball (0 : Space d) t, y ≠ z → ∀ p : Space d,
      ‖p‖ = (3:ℝ) → coerciveTrap K ξ p y=1 := by
    intro y hy _ p hq
    rw [coerciveTrap_small_momentum K ξ (by linarith)]
    exact (trapHamiltonian_radial_value (m := 3) K hξ
      (by simpa [Metric.mem_ball,dist_eq_norm] using hy) hq hhigh').trans
      (trapOscillator_odd (show Odd 3 by decide))
  have hat : ∀ p : Space d, ‖p‖ ≤ (3:ℝ) → coerciveTrap K ξ p z=1 := by
    intro p hp
    rw [coerciveTrap_small_momentum K ξ (by linarith)]
    have hzT : ‖z-(0:Space d)‖ < t := by rw [sub_zero]; linarith
    exact (trapHamiltonian_center_value K hξ (by norm_num) hz hzT hp hhigh').trans
      (trapOscillator_odd (show Odd 3 by decide))
  have hb : ∀ y s, 0 ≤ s → s ≤ t →
      plane (0:Space d) y-s ≤ S s (plane 0) y ∧ S s (plane 0) y ≤ plane 0 y := by
    intro y s hs _
    apply cauchy_unit_barriers hS hx hp le_rfl hplane
    · intro p x hq
      rw [coerciveTrap_small_momentum K ξ (by linarith)]
      exact (trapHamiltonian_range K hξ p x).2
    · intro p x hq
      rw [coerciveTrap_small_momentum K ξ (by linarith)]
      exact (trapHamiltonian_range K hξ p x).1
    · exact hs
  have he := trap_error_of_cylinder_order hcomparison hS (m := 3) (P := 0) (c := 1)
    ht hD hDT le_rfl (by norm_num) zero_le_one le_rfl hplane (by simpa [norm_neg] using hd)
    haway hat hb t ht.le le_rfl
  simpa [plane] using he

/-- At any fixed law with a type-three point at a finite distance and
no higher type, the affine decrease at zero converges to one. -/
theorem coerciveTrap_limit3 (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) {S : Evolution d}
    (hS : SolvesCauchy (coerciveTrap K ξ) S)
    (hthree : (ξ 3).Nonempty) (hhigh : ∀ j > 3, ξ j = ∅) :
    Tendsto (fun t : ℝ => affineDecrease S t 0 0) atTop (𝓝 1) := by
  obtain ⟨z,hz⟩ := hthree
  let D := ‖z‖+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : ‖z‖ ≤ D := by dsimp [D]; linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max (2*D) (3*D/ε))] with t ht
  have ht' : 0 < t := (by positivity : 0 < 2*D).trans (lt_of_le_of_lt (le_max_left _ _) ht)
  have hDT : D ≤ t/2 := by linarith [lt_of_le_of_lt (le_max_left (2*D) (3*D/ε)) ht]
  have hh := coerciveTrap_error3 K hξ hS hz hD ht' hDT hd hhigh
  rw [Real.dist_eq,affineDecrease,decrease,plane,inner_zero_left,zero_sub,
    show -S t (plane (0 : Space d)) 0/t-1 = -(S t (plane (0 : Space d)) 0+t)/t by field_simp; ring,
    abs_div,abs_neg,abs_of_pos ht',div_lt_iff₀ ht']
  exact hh.trans_lt (by linarith [(div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt ht)])

end FiniteRange.HJ
