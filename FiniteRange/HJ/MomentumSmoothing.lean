import FiniteRange.HJ.TrapSmoothness
import Mathlib.Analysis.Calculus.MeanValue
import FiniteRange.HJ.AffineRestriction
import FiniteRange.HJ.GlobalPerturbation

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Filter ContinuousLinearMap
open scoped NNReal Convolution ContDiff Topology

variable {d : ℕ} {Ω : Type*}

local instance : (volume : Measure (Space d)).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ (E := Space d)).measurePreserving.map_eq⟩

/-- A smooth probability kernel on an arbitrarily small momentum ball. -/
structure MomentumKernel (d : ℕ) (ε : ℝ) where
  φ : Space d → ℝ
  smooth : ContDiff ℝ ∞ φ
  nonnegative : ∀ x, 0 ≤ φ x
  compact : HasCompactSupport φ
  outside : ∀ x, ε ≤ ‖x‖ → φ x=0
  mass : ∫ x, φ x=1

/-- The probability-kernel existence statement from X9, in the exact
finite-dimensional form used for momentum regularization. -/
def KernelX9 (d : ℕ) : Prop := ∀ ε > (0:ℝ), Nonempty (MomentumKernel d ε)

/-- G10 convolution in momentum alone. -/
def smoothMomentum {ε : ℝ} (K : MomentumKernel d ε) (H : Hamiltonian d) : Hamiltonian d :=
  fun p x => ∫ y, K.φ y*H (p-y) x

theorem smoothMomentum_integrable {ε : ℝ} (K : MomentumKernel d ε) {H : Hamiltonian d}
    (hH : Continuous (Function.uncurry H)) (p x : Space d) :
    Integrable (fun y => K.φ y*H (p-y) x) := by
  have hcont : Continuous (fun y => H (p-y) x) :=
    hH.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
  exact (K.smooth.continuous.mul hcont).integrable_of_hasCompactSupport K.compact.mul_right

theorem smoothMomentum_convolution {ε : ℝ} (K : MomentumKernel d ε) (H : Hamiltonian d)
    (x : Space d) :
    (fun p => smoothMomentum K H p x) =
      ((fun y => H y x) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] K.φ) := by
  funext p
  unfold smoothMomentum convolution
  have he : (fun y => K.φ y*H (p-y) x) =
      fun y => (fun z => H z x*K.φ (p-z)) (p-y) := by
    funext y
    change K.φ y*H (p-y) x = H (p-y) x*K.φ (p-(p-y))
    rw [sub_sub_cancel]
    ring
  rw [he]
  change (∫ y, H (p-y) x*K.φ (p-(p-y))) = ∫ y, H y x*K.φ (p-y)
  exact (volume.measurePreserving_sub_left p).integral_comp (measurableEmbedding_subLeft p)
    (fun z => H z x*K.φ (p-z))

/-- Averaging preserves any deterministic bounds valid on the enlarged
momentum ball, and coercivity outside a shrunk support radius. -/
theorem smoothMomentum_bound {ε : ℝ} (K : MomentumKernel d ε) {H : Hamiltonian d}
    (hH : Continuous (Function.uncurry H)) {p x : Space d} {a b : ℝ}
    (hb : ∀ y, ‖y‖ < ε → a ≤ H (p-y) x ∧ H (p-y) x ≤ b) :
    a ≤ smoothMomentum K H p x ∧ smoothMomentum K H p x ≤ b := by
  have hi : Integrable K.φ := K.smooth.continuous.integrable_of_hasCompactSupport K.compact
  have hI := smoothMomentum_integrable K hH p x
  constructor
  · rw [← show (∫ y, K.φ y*a)=a by rw [integral_mul_const,K.mass,one_mul]]
    apply integral_mono (hi.mul_const a) hI
    intro y
    by_cases hy : ‖y‖ < ε
    · exact mul_le_mul_of_nonneg_left (hb y hy).1 (K.nonnegative y)
    · change K.φ y*a ≤ K.φ y*H (p-y) x
      rw [K.outside y (le_of_not_gt hy),zero_mul,zero_mul]
  · rw [← show (∫ y, K.φ y*b)=b by rw [integral_mul_const,K.mass,one_mul]]
    apply integral_mono hI (hi.mul_const b)
    intro y
    by_cases hy : ‖y‖ < ε
    · exact mul_le_mul_of_nonneg_left (hb y hy).2 (K.nonnegative y)
    · change K.φ y*H (p-y) x ≤ K.φ y*b
      rw [K.outside y (le_of_not_gt hy),zero_mul,zero_mul]

/-- Difference of two averaged fields on precisely the ball of input
momenta read by the kernel. -/
theorem smoothMomentum_difference {ε : ℝ} (K : MomentumKernel d ε)
    {H G : Hamiltonian d} (hH : Continuous (Function.uncurry H))
    (hG : Continuous (Function.uncurry G)) {p q x z : Space d} {e : ℝ}
    (hpert : ∀ y, ‖y‖ < ε → |H (p-y) x-G (q-y) z| ≤ e) :
    |smoothMomentum K H p x-smoothMomentum K G q z| ≤ e := by
  have hi := (smoothMomentum_integrable K hH p x).sub (smoothMomentum_integrable K hG q z)
  have hk : Integrable K.φ := K.smooth.continuous.integrable_of_hasCompactSupport K.compact
  unfold smoothMomentum
  rw [← integral_sub (smoothMomentum_integrable K hH p x) (smoothMomentum_integrable K hG q z)]
  have he : (fun y => K.φ y*H (p-y) x-K.φ y*G (q-y) z) =
      fun y => K.φ y*(H (p-y) x-G (q-y) z) := by funext y; ring
  rw [he]
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi' : Integrable (fun y => ‖K.φ y*(H (p-y) x-G (q-y) z)‖) := by
    have hh := hi.norm
    change Integrable (fun y => ‖K.φ y*H (p-y) x-K.φ y*G (q-y) z‖) at hh
    simpa only [congrFun he] using hh
  calc
    _ ≤ ∫ y, K.φ y*e := by
      apply integral_mono hi' (hk.mul_const e)
      intro y
      change ‖K.φ y*(H (p-y) x-G (q-y) z)‖ ≤ _
      by_cases hy : ‖y‖ < ε
      · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (K.nonnegative y)]
        exact mul_le_mul_of_nonneg_left (hpert y hy) (K.nonnegative y)
      · change ‖K.φ y*(H (p-y) x-G (q-y) z)‖ ≤ K.φ y*e
        rw [K.outside y (le_of_not_gt hy),zero_mul,zero_mul,norm_zero]
    _ = e := by rw [integral_mul_const,K.mass,one_mul]

/-- The deterministic error on each slope ball follows immediately from
the original momentum modulus. -/
theorem smoothMomentum_error {ε : ℝ} (K : MomentumKernel d ε) (hε : 0 < ε)
    {H : Hamiltonian d} (hH : Continuous (Function.uncurry H)) {P : ℝ}
    (θ : Modulus)
    (hm : ∀ x p q, ‖p‖ ≤ P+ε → ‖q‖ ≤ P+ε →
      |H p x-H q x| ≤ θ ‖p-q‖) (p x : Space d) (hp : ‖p‖ ≤ P) :
    |smoothMomentum K H p x-H p x| ≤ θ ε := by
  let G : Hamiltonian d := fun _ _ => H p x
  have hG : Continuous (Function.uncurry G) := continuous_const
  have he : smoothMomentum K G p x=H p x := by
    unfold smoothMomentum G
    rw [integral_mul_const,K.mass,one_mul]
  rw [← he]
  apply smoothMomentum_difference K hH hG
  intro y hy
  have hnorm : ‖p-y‖ ≤ P+ε := (norm_sub_le _ _).trans (by linarith)
  have hh := hm x (p-y) p hnorm (by linarith)
  rw [show p-y-p = -y by abel,norm_neg] at hh
  exact hh.trans (θ.mono (norm_nonneg _) hε.le hy.le)

/-- The spatial modulus over a slope ball is preserved using the original
modulus on the enlarged ball. -/
theorem smoothMomentum_spatial {ε : ℝ} (K : MomentumKernel d ε) {H : Hamiltonian d}
    (hH : Continuous (Function.uncurry H)) {P : ℝ} (θ : Modulus)
    (hm : ∀ x z p, ‖p‖ ≤ P+ε → |H p x-H p z| ≤ θ ‖x-z‖)
    (p x z : Space d) (hp : ‖p‖ ≤ P) :
    |smoothMomentum K H p x-smoothMomentum K H p z| ≤ θ ‖x-z‖ := by
  apply smoothMomentum_difference K hH hH
  intro y hy
  exact hm x z (p-y) ((norm_sub_le _ _).trans (by linarith))

/-- A common coercive lower bound survives momentum smoothing. -/
theorem smoothMomentum_coercive {ε : ℝ} (K : MomentumKernel d ε) {H : Hamiltonian d}
    (hH : Continuous (Function.uncurry H)) {R a : ℝ}
    (hcoer : ∀ p x, R ≤ ‖p‖ → a ≤ H p x) (p x : Space d) (hp : R+ε ≤ ‖p‖) :
    a ≤ smoothMomentum K H p x := by
  have hi : Integrable K.φ := K.smooth.continuous.integrable_of_hasCompactSupport K.compact
  have hI := smoothMomentum_integrable K hH p x
  rw [← show (∫ y, K.φ y*a)=a by rw [integral_mul_const,K.mass,one_mul]]
  apply integral_mono (hi.mul_const a) hI
  intro y
  by_cases hy : ‖y‖ < ε
  · apply mul_le_mul_of_nonneg_left _ (K.nonnegative y)
    apply hcoer
    linarith [norm_le_norm_sub_add p y]
  · change K.φ y*a ≤ K.φ y*H (p-y) x
    rw [K.outside y (le_of_not_gt hy),zero_mul,zero_mul]

/-- Smoothness in momentum for each fixed spatial variable. -/
theorem smoothMomentum_contDiff {ε : ℝ} (K : MomentumKernel d ε) {H : Hamiltonian d}
    (hH : Continuous (Function.uncurry H)) (x : Space d) :
    ContDiff ℝ ∞ (fun p => smoothMomentum K H p x) := by
  rw [smoothMomentum_convolution K H x]
  have hc : Continuous (fun p => H p x) := hH.comp (continuous_id.prodMk continuous_const)
  exact K.compact.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hc.locallyIntegrable (μ := (volume : Measure (Space d)))) K.smooth

/-- The smoothed momentum derivative vanishes outside the support of
the kernel integrand; its L1 norm provides a deterministic local bound. -/
theorem smoothMomentum_momentum_lipschitz {ε : ℝ} (K : MomentumKernel d ε)
    {H : Hamiltonian d} (hH : Continuous (Function.uncurry H))
    {P A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ p x, ‖p‖ ≤ P+ε → |H p x| ≤ A) (x : Space d) :
    LipschitzOnWith (⟨A*(∫ y, ‖fderiv ℝ K.φ y‖),by
      exact mul_nonneg hA (integral_nonneg fun _ => norm_nonneg _)⟩ : ℝ≥0)
      (fun p => smoothMomentum K H p x) (Metric.closedBall 0 P) := by
  have hc : Continuous (fun p => H p x) := hH.comp (continuous_id.prodMk continuous_const)
  have hK : ContDiff ℝ 1 K.φ := K.smooth.of_le (by simp)
  have hfd := K.compact.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (hc.locallyIntegrable (μ := (volume : Measure (Space d)))) hK
  apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    (fun p _ => ((smoothMomentum_contDiff K hH x).contDiffAt (x := p)).differentiableAt (by simp)) _ (convex_closedBall _ _)
  intro p hp
  have hp' : ‖p‖ ≤ P := by simpa [Metric.mem_closedBall] using hp
  have hd := (hfd p).fderiv
  rw [← smoothMomentum_convolution K H x] at hd
  change ‖fderiv ℝ (fun p => smoothMomentum K H p x) p‖ ≤ A*(∫ y,‖fderiv ℝ K.φ y‖)
  rw [hd]
  unfold convolution
  apply (norm_integral_le_integral_norm _).trans
  have hg : Integrable (fun y => ‖fderiv ℝ K.φ y‖) :=
    (hK.continuous_fderiv (by norm_num)).norm.integrable_of_hasCompactSupport (K.compact.fderiv ℝ).norm
  have hgt := (volume.measurePreserving_sub_left p).integrable_comp_of_integrable hg
  have hfun : ∀ y, ((ContinuousLinearMap.lsmul ℝ ℝ).precompR (Space d) (H y x))
      (fderiv ℝ K.φ (p-y)) = H y x • fderiv ℝ K.φ (p-y) := by
    intro y
    ext v
    rfl
  simp only [hfun]
  calc
    _ ≤ ∫ y, A*‖fderiv ℝ K.φ (p-y)‖ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hgt.const_mul A)
      filter_upwards with y
      rw [norm_smul,Real.norm_eq_abs]
      by_cases hy : ‖p-y‖ ≤ ε
      · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact hb y x (by linarith [norm_le_norm_sub_add y p,norm_sub_rev y p])
      · have hzero : fderiv ℝ K.φ (p-y)=0 := by
          apply (hasFDerivAt_zero_of_eventually_const 0 _).fderiv
          filter_upwards [continuous_norm.continuousAt (Ioi_mem_nhds (lt_of_not_ge hy))]
            with z hz
          exact K.outside z hz.le
        rw [hzero,norm_zero,mul_zero]
        exact mul_nonneg hA (norm_nonneg _)
    _ = _ := by rw [integral_const_mul,(volume.measurePreserving_sub_left p).integral_comp
      (measurableEmbedding_subLeft p) (fun y => ‖fderiv ℝ K.φ y‖)]

end FiniteRange.HJ
