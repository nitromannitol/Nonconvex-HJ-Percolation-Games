import FiniteRange.HJ.TrapSmoothness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Filter
open scoped Topology ContDiff NNReal

variable {d : ℕ}

/-- A smooth scalar radial penalty whose derivative increases from zero to
one on [4,5]. It is exactly zero throughout the radius-four ball. -/
def radialPenalty (r : ℝ) : ℝ :=
  ∫ t in 4..r, Real.smoothTransition (t-4)

theorem radialPenalty_deriv (r : ℝ) :
    HasDerivAt radialPenalty (Real.smoothTransition (r-4)) r := by
  have hc : Continuous (fun t : ℝ => Real.smoothTransition (t-4)) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem radialPenalty_zero {r : ℝ} (hr : r ≤ 4) : radialPenalty r = 0 := by
  unfold radialPenalty
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ≤ 4 := (show t ∈ Icc r 4 by rwa [uIcc_of_ge hr] at ht).2
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht')

theorem radialPenalty_contDiff : ContDiff ℝ ∞ radialPenalty := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun r => (radialPenalty_deriv r).differentiableAt,?_⟩
  have he : deriv radialPenalty = fun r => Real.smoothTransition (r-4) :=
    funext fun r => (radialPenalty_deriv r).deriv
  rw [he]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem radialPenalty_lipschitz : LipschitzWith 1 radialPenalty := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun r => (radialPenalty_deriv r).differentiableAt)
  intro r
  rw [(radialPenalty_deriv r).deriv]
  change ‖Real.smoothTransition (r-4)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem radialPenalty_nonneg (r : ℝ) : 0 ≤ radialPenalty r := by
  by_cases hr : r ≤ 4
  · rw [radialPenalty_zero hr]
  · exact intervalIntegral.integral_nonneg_of_forall (le_of_not_ge hr)
      (fun _ => Real.smoothTransition.nonneg _)

theorem radialPenalty_lower (r : ℝ) : r-5 ≤ radialPenalty r := by
  by_cases hr : r ≤ 5
  · linarith [radialPenalty_nonneg r]
  have hr' : 5 ≤ r := le_of_not_ge hr
  have hc : Continuous (fun t : ℝ => Real.smoothTransition (t-4)) :=
    Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)
  have he : (∫ t in 5..r, Real.smoothTransition (t-4)) = r-5 := by
    have hconst : (∫ t in 5..r, (1:ℝ)) = r-5 := by simp
    rw [← hconst]
    apply intervalIntegral.integral_congr
    intro t ht
    have hh : 5 ≤ t := (show t ∈ Icc 5 r by rwa [uIcc_of_le hr'] at ht).1
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hs := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := (volume : Measure ℝ)) 4 5)
    (hc.intervalIntegrable (μ := (volume : Measure ℝ)) 5 r)
  change radialPenalty 5 + (∫ t in 5..r, Real.smoothTransition (t-4)) = radialPenalty r at hs
  rw [he] at hs
  linarith [radialPenalty_nonneg 5]

def radialCoercive (p : Space d) : ℝ := radialPenalty ‖p‖

theorem radialCoercive_zero {p : Space d} (hp : ‖p‖ ≤ 4) : radialCoercive p = 0 :=
  radialPenalty_zero hp

theorem radialCoercive_contDiff : ContDiff ℝ ∞ (radialCoercive (d := d)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p=0
  · subst p
    have hn : ∀ᶠ q : Space d in 𝓝 0, ‖q‖ < 4 :=
      continuous_norm.continuousAt (Iio_mem_nhds (by simp))
    apply contDiffAt_const.congr_of_eventuallyEq (f₁ := radialCoercive)
    filter_upwards [hn] with q hq
    exact radialCoercive_zero hq.le
  · exact radialPenalty_contDiff.contDiffAt.comp p (contDiffAt_norm ℝ hp)

theorem radialCoercive_lipschitz : LipschitzWith 1 (radialCoercive (d := d)) := by
  change LipschitzWith 1 (radialPenalty ∘ norm)
  simpa using radialPenalty_lipschitz.comp (lipschitzWith_one_norm (E := Space d))

/-- C3's common coercive addition to the bounded trap Hamiltonian. -/
def coerciveTrap (K : TrapKernel d) (ξ : TrapConfiguration d) : Hamiltonian d :=
  fun p x => trapHamiltonian K ξ p x+radialCoercive p

theorem coerciveTrap_contDiff (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) : ContDiff ℝ ∞ (Function.uncurry (coerciveTrap K ξ)) :=
  (trapHamiltonian_contDiff K hξ).add (radialCoercive_contDiff.comp contDiff_fst)

theorem coerciveTrap_lower (K : TrapKernel d) {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ)
    (p x : Space d) : ‖p‖-5 ≤ coerciveTrap K ξ p x := by
  unfold coerciveTrap radialCoercive
  linarith [(trapHamiltonian_range K hξ p x).1,radialPenalty_lower ‖p‖]

theorem coerciveTrap_small_momentum (K : TrapKernel d) (ξ : TrapConfiguration d)
    {p x : Space d} (hp : ‖p‖ ≤ 4) :
    coerciveTrap K ξ p x = trapHamiltonian K ξ p x := by
  simp [coerciveTrap,radialCoercive_zero hp]

theorem coerciveTrap_global_moduli (K : TrapKernel d) :
    ∃ Cp Cx : ℝ≥0, ∀ ξ : TrapConfiguration d, LocallyBoundedTypes ξ →
      (∀ x, LipschitzWith Cp (fun p => coerciveTrap K ξ p x)) ∧
      ∀ p, LipschitzWith Cx (coerciveTrap K ξ p) := by
  obtain ⟨C,hC⟩ := trapOscillator_lipschitz
  let Cx : ℝ≥0 := ⟨∫ y, ‖fderiv ℝ K.φ y‖,integral_nonneg fun _ => norm_nonneg _⟩
  refine ⟨C+1,Cx,?_⟩
  intro ξ hξ
  constructor
  · intro x
    exact (trapHamiltonian_momentum_lipschitz K hξ hC x).add radialCoercive_lipschitz
  · intro p
    change LipschitzWith Cx (fun x => trapHamiltonian K ξ p x+radialCoercive p)
    have h : LipschitzWith Cx (fun x => trapHamiltonian K ξ p x) := trapHamiltonian_spatial_lipschitz K hξ p
    simpa only [add_zero] using h.add (LipschitzWith.const (radialCoercive p))

end FiniteRange.HJ
