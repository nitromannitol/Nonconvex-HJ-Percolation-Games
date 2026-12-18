import FiniteRange.HJ.TrapStationary
import FiniteRange.HJ.TrapAlternating
import FiniteRange.HJ.PoissonGoodVersion
import FiniteRange.HJ.SmoothingKernel

noncomputable section

namespace FiniteRange.HJ

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Smooth bounded trap Hamiltonian, Cauchy well-posedness and both
nonconvergent subsequences for all uniformly continuous data on one
event. -/
structure TrapCounterexample (μ : Measure Ω) (H : Ω → Hamiltonian d) (S : Ω → Evolution d) : Prop where
  random : ContinuousRandomField H
  regular : UniformRegularity H
  stationary : Stationary μ H
  finiteRange : FiniteRangeDependence μ H
  rangeBound : ∀ E F : Set (Space d), SeparatedBy (3/4) E F →
    Indep (restrictionSigma H E) (restrictionSigma H F) μ
  smooth : ∀ w, ContDiff ℝ ∞ (Function.uncurry (H w))
  range : ∀ w p x, 0 ≤ H w p x ∧ H w p x ≤ 1
  solves : ∀ w, SolvesCauchy (H w) (S w)
  scaled : ∀ w ε, 0 < ε → SolvesCauchy (rescaledHamiltonian (H w) ε) (rescaledEvolution (S w) ε)
  oscillates : ∀ᵐ w ∂μ,
    Filter.liminf (fun t : ℝ => affineDecrease (S w) t 0 0) atTop = 0 ∧
    Filter.limsup (fun t : ℝ => affineDecrease (S w) t 0 0) atTop = 1
  uniformAffine : ∀ᵐ w ∂μ, ∀ P J η : ℝ, 0 ≤ P → 0 ≤ J → 0 < η →
    ∀ᶠ m : ℕ in atTop, ∀ x p : Space d, ‖x‖ ≤ J*trapTime m → ‖p‖ ≤ P →
      |affineDecrease (S w) (trapTime m) x p-trapOscillator m| ≤ η
  rescaledLipschitz : ∀ᵐ w ∂μ, ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
    ∀ P : ℝ, 0 ≤ P → P ≤ (m:ℝ)-2 → ∀ g : Space d → ℝ, SpatialLipschitz P g →
      ∀ x : Space d, ‖x‖ ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ (m:ℝ) →
        |rescaledEvolution (S w) (trapTime m)⁻¹ t g x-g x+trapOscillator m*t| ≤
          ((m:ℝ)+P)/trapScale m
  alternating : ∀ᵐ w ∂μ, ∀ g : Space d → ℝ, UniformContinuous g →
    ∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      TendstoUniformlyOn
        (fun (n : ℕ) (z : SpaceTime d) => rescaledEvolution (S w) (trapTime (2*n))⁻¹ z.2 g z.1)
        (fun z => g z.1) atTop {z | ‖z.1‖ ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ T} ∧
      TendstoUniformlyOn
        (fun (n : ℕ) (z : SpaceTime d) => rescaledEvolution (S w) (trapTime (2*n+1))⁻¹ z.2 g z.1)
        (fun z => g z.1-z.2) atTop {z | ‖z.1‖ ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ T}

omit [MeasurableSpace Ω] in
theorem trap_uniformRegularity (K : TrapKernel d) {ξ : Ω → TrapConfiguration d}
    (hξ : ∀ w, LocallyBoundedTypes (ξ w)) :
    UniformRegularity (fun w => trapHamiltonian K (ξ w)) := by
  obtain ⟨C,hC⟩ := trapOscillator_lipschitz
  let A := ∫ y, ‖fderiv ℝ K.φ y‖
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  intro P hP
  refine ⟨C,C.property,linearModulus A hA,?_,?_⟩
  · intro w x p q hp hq
    have hh := (trapHamiltonian_momentum_lipschitz K (hξ w) hC x).dist_le_mul p q
    rw [Real.dist_eq,dist_eq_norm] at hh
    exact hh
  · intro w x y p hp
    have h := (trapHamiltonian_spatial_lipschitz K (hξ w) p).dist_le_mul x y
    rw [Real.dist_eq,dist_eq_norm] at h
    exact h

theorem trapKernel_of_X9 (X9 : KernelX9 d) : Nonempty (TrapKernel d) := by
  obtain ⟨K⟩ := X9 (1/8) (by norm_num)
  exact ⟨⟨K.φ,K.smooth,K.nonnegative,K.compact,K.outside,K.mass⟩⟩

/-- H2 at the level of a locally finite Poisson realization with joint
count laws. All PDE, probability, and simultaneous limit steps are proved. -/
theorem trap_counterexample_of_law (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X9 : ApproximationX9 d) (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d)) (K : TrapKernel d) :
    ∃ S : Ω → Evolution d, TrapCounterexample μ (fun w => trapHamiltonian K (Q.points w)) S := by
  choose S hsol hadd hsemi hcon using fun w => trap_evolution X1 X2 X9 K (Q.locallyBounded w)
  exact ⟨S,⟨trap_continuousRandomField Q K,trap_uniformRegularity K Q.locallyBounded,
    trap_field_stationary Q K,trap_field_finiteRange Q K,trap_range_bound Q K,
    fun w => trapHamiltonian_contDiff K (Q.locallyBounded w),
    fun w => trapHamiltonian_range K (Q.locallyBounded w),
    hsol,fun w ε hε => scaledCauchySolution (hsol w) hε,
    trap_H2_ae hd Q K S hsol,
    (trap_C4_ae X9 hd Q K S hsol hcon).mono fun _ h => h.1,
    (trap_uniform_error_ae hd Q K S hsol).mono fun _ h => h.mono fun _ hm =>
      ⟨hm.1,fun _ hP hPm _ hg => trap_rescaled_bound hP hg hm.2 hPm⟩,
    trap_alternating_ae X9 hd Q K S hsol hcon⟩⟩

/-- The same H2 result from raw marked Poisson input once its count-law
stationarity is derived. The a.e. local boundedness and good configuration
version are obtained inside the proof. -/
theorem trap_counterexample_of_raw (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X9 : ApproximationX9 d) (X9K : KernelX9 d) (hd : 1 ≤ d)
    (N : RawMarkedPoisson (d := d) μ (trapIntensity d))
    (hstat : ∀ a : Space d,
      Measure.map (fun w (A : MarkedCountIndex d) => N.count w (markedTranslate a A)) μ =
      Measure.map (fun w (A : MarkedCountIndex d) => N.count w A) μ) :
    ∃ (H : Ω → Hamiltonian d) (S : Ω → Evolution d), TrapCounterexample μ H S := by
  obtain ⟨Q,_⟩ := N.goodVersion (trapIntensity_nonneg d) (trapIntensity_summable hd) hstat
  obtain ⟨K⟩ := trapKernel_of_X9 X9K
  obtain ⟨S,hS⟩ := trap_counterexample_of_law X1 X2 X9 hd Q K
  exact ⟨_,S,hS⟩

end FiniteRange.HJ
