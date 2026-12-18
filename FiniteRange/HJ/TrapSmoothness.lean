import FiniteRange.HJ.TrapField
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Filter ContinuousLinearMap
open scoped Topology ContDiff Convolution NNReal

variable {d : ℕ}

private local instance : (volume : Measure (Space d)).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ (E := Space d)).measurePreserving.map_eq⟩

/-- A smooth weight for each type, defined by integrating the corresponding
largest-type indicator against the kernel. -/
def trapWeight (K : TrapKernel d) (ξ : TrapConfiguration d) (j : ℕ) (x : Space d) : ℝ :=
  ∫ y, ({y | largestType ξ y = j} : Set (Space d)).indicator (fun _ => (1:ℝ)) y * K.φ (x-y)

theorem trapWeight_contDiff (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) (j : ℕ) :
    ContDiff ℝ ∞ (trapWeight K ξ j) := by
  let f := ({y | largestType ξ y = j} : Set (Space d)).indicator (fun _ => (1:ℝ))
  have hfm : Measurable f := measurable_const.indicator
    ((measurable_largestType hξ) (measurableSet_singleton j))
  have hfi : LocallyIntegrable f volume := (locallyIntegrable_const (μ := volume) (1:ℝ)).mono
    hfm.aestronglyMeasurable (ae_of_all _ fun y => by
      by_cases hy : largestType ξ y = j <;> simp [f,hy])
  exact K.compact.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hfi K.smooth

/-- Local finiteness reduces the smoothness of the joint Hamiltonian to a
finite sum of smooth products of momentum profiles and convolution weights. -/
theorem trapHamiltonian_contDiff (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) :
    ContDiff ℝ ∞ (Function.uncurry (trapHamiltonian K ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨N,hN⟩ := hξ z.2 3
  have hlocal : ∀ y, ‖y-z.2‖ < 2 → largestType ξ y ≤ N := by
    intro y hy
    apply (largestType_le_iff hξ y N).mpr
    intro j hj
    obtain ⟨hj,w,hw,hwy⟩ := hj
    apply hN
    refine ⟨hj,w,hw,?_⟩
    have h := norm_add_le (w-y) (y-z.2)
    rw [show w-y+(y-z.2)=w-z.2 by abel] at h
    linarith
  let F : Space d × Space d → ℝ := fun z =>
    ∑ j ∈ Finset.range (N+1), trapMomentum j z.1 * trapWeight K ξ j z.2
  have hF : ContDiff ℝ ∞ F :=
    ContDiff.sum fun j _ =>
      ((trapMomentum_contDiff j).comp contDiff_fst).mul ((trapWeight_contDiff K hξ j).comp contDiff_snd)
  apply hF.contDiffAt.congr_of_eventuallyEq
  have hn : ∀ᶠ w : Space d × Space d in 𝓝 z, ‖w.2-z.2‖ < 1 :=
    (continuous_norm.comp (continuous_snd.sub continuous_const)).continuousAt
      (Iio_mem_nhds (by simp))
  filter_upwards [hn] with w hw
  have heq : (fun y => K.φ (w.2-y)*trapMomentum (largestType ξ y) w.1) =
      fun y => ∑ j ∈ Finset.range (N+1), trapMomentum j w.1 *
        ({y | largestType ξ y = j} : Set (Space d)).indicator (fun _ => (1:ℝ)) y * K.φ (w.2-y) := by
    funext y
    by_cases hy : ‖w.2-y‖ < 1/8
    · have hy' : ‖y-z.2‖ < 2 := by
        have hh := norm_add_le (y-w.2) (w.2-z.2)
        rw [show y-w.2+(w.2-z.2)=y-z.2 by abel,norm_sub_rev y w.2] at hh
        linarith
      have hindex : largestType ξ y ∈ Finset.range (N+1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hlocal y hy'))
      rw [Finset.sum_eq_single_of_mem (largestType ξ y) hindex]
      · simp
        ring
      · intro j hj hne
        simp [show largestType ξ y ≠ j from Ne.symm hne]
    · rw [K.outside _ (le_of_not_gt hy),zero_mul]
      simp
  change trapHamiltonian K ξ w.1 w.2 = F w
  unfold trapHamiltonian F
  rw [heq, integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [trapWeight, ← integral_const_mul]
    congr 1
    funext y
    ring
  · intro j hj
    have hfm : Measurable (fun y : Space d =>
        ({y | largestType ξ y = j} : Set (Space d)).indicator (fun _ => (1:ℝ)) y) :=
      measurable_const.indicator ((measurable_largestType hξ) (measurableSet_singleton j))
    apply (K.integrable_translate w.2).mono
    · exact ((measurable_const.mul hfm).mul
        (K.smooth.continuous.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable
    · filter_upwards with y
      by_cases hy : largestType ξ y = j
      · simp [hy,trapMomentum,Real.norm_eq_abs,abs_of_nonneg (K.nonnegative _),
          abs_of_nonneg (trapOscillator_nonneg _)]
        exact mul_le_of_le_one_left (K.nonnegative _) (trapOscillator_le_one _)
      · simp [hy]

/-- The exact supremum of the oscillator derivative is finite by
periodicity and is a global Lipschitz constant. -/
theorem trapOscillator_lipschitz_exact : ∃ C : ℝ≥0,
    (C:ℝ) = sSup (Set.range fun r => ‖deriv trapOscillator r‖) ∧
    LipschitzWith C trapOscillator := by
  have hper : Function.Periodic (deriv trapOscillator) 2 := by
    intro x
    rw [← deriv_comp_add_const]
    rw [show (fun y => trapOscillator (y+2)) = trapOscillator from funext trapOscillator_periodic]
  have hb := hper.isBounded_of_continuous (by norm_num) (trapOscillator_contDiff.continuous_deriv (by simp))
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  have hbound : BddAbove (Set.range fun r => ‖deriv trapOscillator r‖) := by
    refine ⟨M,?_⟩
    rintro _ ⟨r,rfl⟩
    exact hM _ ⟨r,rfl⟩
  let C := sSup (Set.range fun r => ‖deriv trapOscillator r‖)
  have hC (r : ℝ) : ‖deriv trapOscillator r‖ ≤ C := le_csSup hbound ⟨r,rfl⟩
  let C' : ℝ≥0 := ⟨C,(norm_nonneg _).trans (hC 0)⟩
  refine ⟨C',rfl,lipschitzWith_of_nnnorm_deriv_le (trapOscillator_contDiff.differentiable (by simp)) ?_⟩
  intro x
  exact hC x

theorem trapOscillator_lipschitz : ∃ C : ℝ≥0, LipschitzWith C trapOscillator := by
  obtain ⟨C,_,hC⟩ := trapOscillator_lipschitz_exact
  exact ⟨C,hC⟩

theorem trapMomentum_lipschitz {C : ℝ≥0} (hC : LipschitzWith C trapOscillator) (j : ℕ) :
    LipschitzWith C (trapMomentum (d := d) j) := by
  have h : LipschitzWith 1 (fun p : Space d => max ‖p‖ (j : ℝ)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_eq_norm]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le _ _)
  change LipschitzWith C (fun p : Space d => trapOscillator (max ‖p‖ (j : ℝ)))
  simpa only [mul_one,Function.comp_def] using hC.comp h

/-- The momentum Lipschitz constant of the oscillator is preserved by
averaging, uniformly over every locally finite input field. -/
theorem trapHamiltonian_momentum_lipschitz (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) {C : ℝ≥0} (hC : LipschitzWith C trapOscillator)
    (x : Space d) : LipschitzWith C (fun p => trapHamiltonian K ξ p x) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq]
  unfold trapHamiltonian
  rw [← integral_sub (trapHamiltonian_integrable K hξ p x) (trapHamiltonian_integrable K hξ q x)]
  have he : (fun y => K.φ (x-y)*trapMomentum (largestType ξ y) p -
      K.φ (x-y)*trapMomentum (largestType ξ y) q) =
      fun y => K.φ (x-y)*(trapMomentum (largestType ξ y) p-trapMomentum (largestType ξ y) q) := by
    funext y
    ring
  rw [he,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi := ((trapHamiltonian_integrable K hξ p x).sub (trapHamiltonian_integrable K hξ q x)).norm
  change Integrable (fun y => ‖K.φ (x-y)*trapMomentum (largestType ξ y) p-
    K.φ (x-y)*trapMomentum (largestType ξ y) q‖) volume at hi
  simp only [congrFun he] at hi
  calc
    _ ≤ ∫ y, K.φ (x-y)*((C:ℝ)*dist p q) := by
      apply integral_mono hi ((K.integrable_translate x).mul_const _)
      intro y
      change ‖K.φ (x-y)*(trapMomentum (largestType ξ y) p-trapMomentum (largestType ξ y) q)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (K.nonnegative _)]
      apply mul_le_mul_of_nonneg_left _ (K.nonnegative _)
      exact (trapMomentum_lipschitz hC (largestType ξ y)).dist_le_mul p q
    _ = _ := by rw [integral_mul_const,K.mass_translate,one_mul]

/-- The spatial constant is the L1 norm of the derivative of the kernel,
independent of the type, its intensity and the momentum. -/
theorem trapHamiltonian_spatial_lipschitz (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) (p : Space d) :
    LipschitzWith (⟨∫ y, ‖fderiv ℝ K.φ y‖,integral_nonneg fun _ => norm_nonneg _⟩ : ℝ≥0)
      (trapHamiltonian K ξ p) := by
  let f : Space d → ℝ := fun y => trapMomentum (largestType ξ y) p
  have hfm : Measurable f := (measurable_of_countable (fun j : ℕ => trapMomentum j p)).comp
    (measurable_largestType hξ)
  have hfi : LocallyIntegrable f volume := (locallyIntegrable_const (μ := volume) (1:ℝ)).mono
    hfm.aestronglyMeasurable (ae_of_all _ fun y => by
      change ‖trapOscillator (max ‖p‖ (largestType ξ y : ℝ))‖ ≤ ‖(1 : ℝ)‖
      rw [Real.norm_eq_abs,abs_of_nonneg (trapOscillator_nonneg _)]
      simpa only [norm_one] using trapOscillator_le_one (max ‖p‖ (largestType ξ y)))
  have hK : ContDiff ℝ 1 K.φ := K.smooth.of_le (by simp)
  have hfd := K.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hfi hK
  have hdiff : Differentiable ℝ (trapHamiltonian K ξ p) :=
    ((trapHamiltonian_contDiff K hξ).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  apply lipschitzWith_of_nnnorm_fderiv_le hdiff
  intro x
  have he : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K.φ) = trapHamiltonian K ξ p := by
    funext x
    unfold trapHamiltonian convolution
    simp only [lsmul_apply,smul_eq_mul]
    congr 1
    funext y
    exact mul_comm _ _
  have hd := (hfd x).fderiv
  rw [he] at hd
  change ‖fderiv ℝ (trapHamiltonian K ξ p) x‖ ≤ ∫ y, ‖fderiv ℝ K.φ y‖
  rw [hd]
  unfold convolution
  apply (norm_integral_le_integral_norm _).trans
  have hg : Integrable (fun y => ‖fderiv ℝ K.φ y‖) :=
    (hK.continuous_fderiv (by norm_num)).norm.integrable_of_hasCompactSupport (K.compact.fderiv ℝ).norm
  have hgt := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hg
  have hfun : (fun y => ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space d) (f y))
      (fderiv ℝ K.φ (x-y))) = fun y => f y • fderiv ℝ K.φ (x-y) := by
    funext y
    ext v
    rfl
  simp only [congrFun hfun]
  calc
    _ ≤ ∫ y, ‖fderiv ℝ K.φ (x-y)‖ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _) hgt
      filter_upwards with y
      rw [norm_smul]
      change ‖trapOscillator (max ‖p‖ (largestType ξ y : ℝ))‖ * _ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (trapOscillator_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg (fderiv ℝ K.φ (x-y))) (trapOscillator_le_one _)
    _ = _ := (volume.measurePreserving_sub_left x).integral_comp
      (measurableEmbedding_subLeft x) (fun y => ‖fderiv ℝ K.φ y‖)

end FiniteRange.HJ
