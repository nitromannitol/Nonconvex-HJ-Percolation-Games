import FiniteRange.HJ.TrapSmoothness
import FiniteRange.HJ.TrapComparison
import FiniteRange.HJ.TrapLimits
import FiniteRange.HJ.TrapProbability
import FiniteRange.HJ.ScaledSolution
import FiniteRange.HJ.CauchyEvolution

noncomputable section

namespace FiniteRange.HJ

open Set Filter MeasureTheory Metric
open scoped Topology

variable {d : ℕ}

/-- A linear modulus corresponding to a nonnegative Lipschitz constant. -/
def linearModulus (C : ℝ) (hC : 0 ≤ C) : Modulus where
  toFun := fun r => C*r
  nonneg := fun _ hr => mul_nonneg hC hr
  mono := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hC
  atZero := mul_zero _
  continuousAtZero := (continuous_const.mul continuous_id).continuousAt

/-- The global comparison moduli of the smooth bounded counterexample. -/
theorem trap_comparison_moduli (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) :
    UniformSpatialContinuityOn (trapHamiltonian K ξ) Set.univ ∧
    UniformMomentumContinuityOn (trapHamiltonian K ξ) Set.univ := by
  let A := ∫ y, ‖fderiv ℝ K.φ y‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨C,hC⟩ := trapOscillator_lipschitz
  constructor
  · intro η hη
    refine ⟨η/(A+1),by positivity,?_⟩
    intro p hp x y hd
    have h := (trapHamiltonian_spatial_lipschitz K hξ p).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at h
    have h' := (lt_div_iff₀ (show 0 < A+1 by positivity)).mp hd
    exact h.trans (by change A*‖x-y‖ ≤ η; nlinarith)
  · intro η hη
    refine ⟨η/((C:ℝ)+1),by positivity,?_⟩
    intro x p q hp hq hd
    have h := (trapHamiltonian_momentum_lipschitz K hξ hC x).dist_le_mul p q
    rw [Real.dist_eq,dist_eq_norm] at h
    have h' := (le_div_iff₀ (show 0 < (C:ℝ)+1 by positivity)).mp hd
    exact h.trans (by nlinarith [norm_nonneg (p-q)])

theorem trap_evolution (X1 : PerronX1 d) (X2 : StabilityX2 d) (X9 : ApproximationX9 d)
    (K : TrapKernel d) {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ) :
    ∃ S : Evolution d, SolvesCauchy (trapHamiltonian K ξ) S ∧ AddsConstants S ∧
      IsEvolutionSemigroup S ∧ (∀ g f, UniformContinuous g → UniformContinuous f →
        ∀ e, (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |S t g x-S t f x| ≤ e) := by
  let H := trapHamiltonian K ξ
  have hc := (trapHamiltonian_contDiff K hξ).continuous
  obtain ⟨hx,hp⟩ := trap_comparison_moduli K hξ
  let C := ∫ y, ‖fderiv ℝ K.φ y‖
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  let θ := linearModulus C hC
  have hm : ∀ x y p, |H p x-H p y| ≤ θ ‖x-y‖ := by
    intro x y p
    have h := (trapHamiltonian_spatial_lipschitz K hξ p).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at h
    exact h
  have hbound : ∀ p x, |H p x| ≤ 1 := by
    intro p x
    obtain ⟨h₀,h₁⟩ := trapHamiltonian_range K hξ p x
    rw [abs_of_nonneg h₀]
    exact h₁
  apply evolution_of_comparable
  apply cauchy_of_lipschitz_approximation X2 X9 H hc
  intro g P hP hg
  obtain ⟨u,hu,_,_,_⟩ := bounded_cauchy_solution X1 H hc hP zero_le_one hg hbound θ hm
  exact ⟨u,comparable_of_global hx hp hu⟩

/-- The one-sided barriers used in the cone comparison, obtained by full-strip
comparison of the actual evolution against the time-affine Lipschitz datum. -/
theorem cauchy_unit_barriers {H : Hamiltonian d} {S : Evolution d} (hS : SolvesCauchy H S)
    (hx : UniformSpatialContinuityOn H Set.univ) (hp : UniformMomentumContinuityOn H Set.univ)
    {g : Space d → ℝ} {P : ℝ} (hP : 0 ≤ P) (hg : SpatialLipschitz P g)
    (hupper : ∀ p x, ‖p‖ ≤ P → H p x ≤ 1)
    (hlower : ∀ p x, ‖p‖ ≤ P → 0 ≤ H p x) :
    ∀ x t, 0 ≤ t → g x-t ≤ S t g x ∧ S t g x ≤ g x := by
  intro x t ht
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hdom : openStrip d T ⊆ positiveTime d := fun z hz => ⟨Set.mem_univ _,hz.2.1⟩
  let u : SpaceTime d → ℝ := fun z => S z.2 g z.1
  have hu := hS g (spatialLipschitz_uniformContinuous hP hg)
  have huc := hu.2.2 T hT.le
  obtain ⟨A,hA,hdev⟩ := uniform_strip_deviation hT.le huc
  have htrace : ∀ x, u (x,0)=g x := hu.2.1
  have hsub := subsolution_restrict_open hu.1.2.1 (isOpen_openStrip d T) hdom
  have hsup := supersolution_restrict_open hu.1.2.2 (isOpen_openStrip d T) hdom
  let lo : SpaceTime d → ℝ := fun z => g z.1-z.2
  let hi : SpaceTime d → ℝ := fun z => g z.1
  have hgc := (spatialLipschitz_uniformContinuous hP hg).continuous
  have hlo : Continuous lo := by unfold lo; fun_prop
  have hhi : Continuous hi := hgc.comp continuous_fst
  have hlos : IsSubsolution H (openStrip d T) lo := by
    simpa [lo] using time_lower_barrier (isOpen_openStrip d T) hP hg hupper
  have hhis : IsSupersolution H (openStrip d T) hi := by
    simpa [hi] using time_upper_barrier (A := 0) (isOpen_openStrip d T) hP hg (by simpa using hlower)
  have hbd₁ : ∀ z ∈ closedStrip d T, lo z-u z ≤ A := by
    intro z hz
    have h := (abs_le.mp (hdev z.1 z.2 hz.2.1 hz.2.2)).1
    change -A ≤ u (z.1,z.2)-u (z.1,0) at h
    rw [htrace] at h
    change g z.1-z.2-u (z.1,z.2) ≤ A
    linarith [hz.2.1]
  have hbd₂ : ∀ z ∈ closedStrip d T, u z-hi z ≤ A := by
    intro z hz
    have h := (abs_le.mp (hdev z.1 z.2 hz.2.1 hz.2.2)).2
    change u (z.1,z.2)-u (z.1,0) ≤ A at h
    rw [htrace] at h
    exact h
  have hz : (x,t) ∈ closedStrip d T := ⟨Set.mem_univ _,ht,by dsimp [T]; linarith⟩
  have htT : t < T := by dsimp [T]; linarith
  exact ⟨strip_comparison_global hx hp hT hlo.continuousOn.upperSemicontinuousOn
      huc.continuousOn.lowerSemicontinuousOn hlos hsup (fun y => by change g y-0 ≤ u (y,0); rw [htrace,sub_zero]) hbd₁ (x,t) hz htT,
    strip_comparison_global hx hp hT huc.continuousOn.upperSemicontinuousOn
      hhi.continuousOn.lowerSemicontinuousOn hsub hhis (fun y => by change u (y,0) ≤ g y; rw [htrace]) hbd₂ (x,t) hz htT⟩

/-- C2 for the actual largest-type convolution. -/
theorem trap_error (K : TrapKernel d) {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ)
    {S : Evolution d} (hS : SolvesCauchy (trapHamiltonian K ξ) S)
    {m : ℕ} (hm : 2 ≤ m) {x z : Space d} (hz : z ∈ ξ m)
    {T D P : ℝ} (hT : 0 < T) (hD : 0 < D) (hDT : D ≤ T/2)
    (hP : 0 ≤ P) (hPm : P ≤ (m:ℝ)-2) {f : Space d → ℝ} (hf : SpatialLipschitz P f)
    (hd : ‖x-z‖ ≤ D)
    (hhigh : ∀ j > m, ∀ w ∈ ξ j, T+1 ≤ ‖w-x‖) :
    ∀ t, 0 ≤ t → t ≤ T →
      |S t f x-f x+trapOscillator m*t| ≤ ((m:ℝ)+P)*D := by
  obtain ⟨hx,hp⟩ := trap_comparison_moduli K hξ
  have hcomparison : CylinderOrder (trapHamiltonian K ξ) :=
    cylinder_comparison_uniform _ (fun η hη => by
      obtain ⟨δ,hδ,hmod⟩ := hx η hη
      exact ⟨δ,hδ,fun p x y => hmod p (Set.mem_univ _) x y⟩)
  have hzT : ‖z-x‖ < T := by rw [norm_sub_rev]; linarith
  exact trap_error_of_cylinder_order hcomparison hS hT hD hDT hP hPm
    (trapOscillator_nonneg _) (trapOscillator_le_one _) hf hd
    (fun y hy _ p hp => trapHamiltonian_radial_value K hξ (by simpa [Metric.mem_ball,dist_eq_norm] using hy)
      hp hhigh)
    (fun p hp => trapHamiltonian_center_value K hξ hm hz hzT hp hhigh)
    (fun y t ht _ => cauchy_unit_barriers hS hx hp hP hf
      (fun p x _ => (trapHamiltonian_range K hξ p x).2)
      (fun p x _ => (trapHamiltonian_range K hξ p x).1) y t ht)

end FiniteRange.HJ
