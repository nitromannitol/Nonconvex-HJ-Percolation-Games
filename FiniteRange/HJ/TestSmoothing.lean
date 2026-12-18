import FiniteRange.HJ.Symmetries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace FiniteRange.HJ

open Set Filter InnerProductSpace ContinuousLinearMap
open scoped Topology

variable {d : ℕ}

/-- The C² test convention used by the deterministic reduction theorem. -/
def IsC2Subsolution (H : Hamiltonian d) (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) : Prop :=
  UpperSemicontinuousOn u D ∧
  ∀ z ∈ D, ∀ φ : SpaceTime d → ℝ, ContDiffAt ℝ 2 φ z →
    ∀ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMaxOn (fun y => u y-φ y) D z → r+H p z.1 ≤ 0

def IsC2Supersolution (H : Hamiltonian d) (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) : Prop :=
  LowerSemicontinuousOn u D ∧
  ∀ z ∈ D, ∀ φ : SpaceTime d → ℝ, ContDiffAt ℝ 2 φ z →
    ∀ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMinOn (fun y => u y-φ y) D z → 0 ≤ r+H p z.1

/-- X9 applied to a C¹ test on a smaller closed ball. Values and first
derivatives converge uniformly there by ordinary smoothing. -/
def TestSmoothingX9 (d : ℕ) : Prop :=
  ∀ (φ : SpaceTime d → ℝ) (z : SpaceTime d), ContDiffAt ℝ 1 φ z →
    ∀ R > (0:ℝ), ∃ r > 0, r ≤ R ∧ ∃ ψ : ℕ → SpaceTime d → ℝ,
      ∀ n y, y ∈ Metric.closedBall z r →
        ContDiffAt ℝ 2 (ψ n) y ∧ |ψ n y-φ y| ≤ 1/(n+1:ℝ) ∧
        ‖fderiv ℝ (ψ n) y-fderiv ℝ φ y‖ ≤ 1/(n+1:ℝ)

/-- Smooth strictness penalty in the space-time product. -/
def strictTestPenalty (z y : SpaceTime d) : ℝ :=
  ‖y.1-z.1‖^2+(y.2-z.2)^2

theorem strictTestPenalty_bound (z y : SpaceTime d) : dist y z ^ 2 ≤ strictTestPenalty z y := by
  change (max (dist y.1 z.1) (dist y.2 z.2))^2 ≤ _
  rw [dist_eq_norm,Real.dist_eq]
  by_cases h : ‖y.1-z.1‖ ≤ |y.2-z.2|
  · rw [max_eq_right h,sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · rw [max_eq_left (le_of_not_ge h)]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem strictTestPenalty_contDiff (z : SpaceTime d) : ContDiff ℝ 1 (strictTestPenalty z) := by
  unfold strictTestPenalty
  have hs : ContDiff ℝ 1 (fun y : SpaceTime d => y.1-z.1) := contDiff_fst.sub contDiff_const
  have ht : ContDiff ℝ 1 (fun y : SpaceTime d => y.2-z.2) := contDiff_snd.sub contDiff_const
  exact (contDiff_norm_sq ℝ).comp hs |>.add (ht.pow 2)

theorem strictTestPenalty_deriv (z : SpaceTime d) :
    HasFDerivAt (strictTestPenalty z) (0 : SpaceTime d →L[ℝ] ℝ) z := by
  have hs := ((hasFDerivAt_fst : HasFDerivAt Prod.fst
    (ContinuousLinearMap.fst ℝ (Space d) ℝ) z).sub_const z.1).norm_sq
  have ht := ((hasFDerivAt_snd : HasFDerivAt Prod.snd
    (ContinuousLinearMap.snd ℝ (Space d) ℝ) z).sub_const z.2).pow 2
  apply (hs.add ht).congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp

/-- The spatial and temporal coordinates of any derivative in space-time. -/
def jetMomentum (D : SpaceTime d →L[ℝ] ℝ) : Space d :=
  (toDual ℝ (Space d)).symm (D.comp (ContinuousLinearMap.inl ℝ (Space d) ℝ))

def jetTime (D : SpaceTime d →L[ℝ] ℝ) : ℝ := D (0,1)

theorem jet_coordinates (D : SpaceTime d →L[ℝ] ℝ) :
    jet (jetMomentum D) (jetTime D) = D := by
  apply ContinuousLinearMap.ext
  intro y
  rw [jet_apply,plane,jetMomentum,toDual_symm_apply]
  change D (y.1,0)+D (0,1)*y.2=D y
  have he : D (0,y.2) = y.2*D (0,1) := by
    rw [← show y.2 • ((0,1) : SpaceTime d) = (0,y.2) by simp,map_smul,smul_eq_mul]
  rw [mul_comm,← he,← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

theorem continuous_jetMomentum : Continuous (jetMomentum (d := d)) := by
  have hc : Continuous (fun D : SpaceTime d →L[ℝ] ℝ =>
      D.comp (ContinuousLinearMap.inl ℝ (Space d) ℝ)) :=
    ((ContinuousLinearMap.compL ℝ (Space d) (SpaceTime d) ℝ).continuous).clm_apply continuous_const
  exact (toDual ℝ (Space d)).symm.continuous.comp hc

theorem continuous_jetTime : Continuous (jetTime (d := d)) :=
  continuous_id.clm_apply continuous_const

/-- A C² subsolution satisfies the C¹ upper test by strictification,
smoothing and passage through interior maximizing contacts. -/
theorem c2_subsolution_implies_c1 (X9 : TestSmoothingX9 d)
    {H : Hamiltonian d} (hH : Continuous (Function.uncurry H))
    {D : Set (SpaceTime d)} (hD : IsOpen D) {u : SpaceTime d → ℝ}
    (hu : IsC2Subsolution H D u) :
    IsSubsolution H D u := by
  refine ⟨hu.1,?_⟩
  intro z hz φ hφ p r hd hm
  have hlocal := hm.isLocalMax (hD.mem_nhds hz)
  have hset : {y : SpaceTime d | y ∈ D ∧ u y-φ y ≤ u z-φ z} ∈ 𝓝 z :=
    Filter.inter_mem (hD.mem_nhds hz) hlocal
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp hset
  let Φ : SpaceTime d → ℝ := fun y => φ y+strictTestPenalty z y
  have hΦ : ContDiffAt ℝ 1 Φ z := hφ.add (strictTestPenalty_contDiff z).contDiffAt
  have hdΦ : HasFDerivAt Φ (jet p r) z := by
    have h := hd.add (strictTestPenalty_deriv z)
    rw [add_zero] at h
    change HasFDerivAt (fun y => φ y+strictTestPenalty z y) (jet p r) z at h
    exact h
  obtain ⟨s,hs,hsR,ψ,hψ⟩ := X9 Φ z hΦ (R/2) (half_pos hR)
  let B := Metric.closedBall z s
  have hBD : B ⊆ D := by
    intro y hy
    exact (hR' (show y ∈ Metric.ball z R from
      (Metric.mem_closedBall.mp hy).trans_lt (by linarith))).1
  have hmaxφ : ∀ y ∈ B, u y-φ y ≤ u z-φ z := by
    intro y hy
    exact (hR' (show y ∈ Metric.ball z R from
      (Metric.mem_closedBall.mp hy).trans_lt (by linarith))).2
  have hzB : z ∈ B := Metric.mem_closedBall_self hs.le
  have hcomp : IsCompact B := isCompact_closedBall _ _
  have hsc : ∀ n, UpperSemicontinuousOn (fun y => u y-ψ n y) B := by
    intro n
    have hc : ContinuousOn (ψ n) B := fun y hy => (hψ n y hy).1.continuousAt.continuousWithinAt
    have hh := (hu.1.mono hBD).add hc.neg.upperSemicontinuousOn
    change UpperSemicontinuousOn (fun y => u y + -(ψ n y)) B at hh
    simpa only [sub_eq_add_neg] using hh
  choose y hy hmax using fun n => (hsc n).exists_isMaxOn ⟨z,hzB⟩ hcomp
  have hdist : ∀ n, dist (y n) z^2 ≤ 2/(n+1:ℝ) := by
    intro n
    have ha := hmax n hzB
    change u z-ψ n z ≤ u (y n)-ψ n (y n) at ha
    have h₁ := (abs_le.mp (hψ n z hzB).2.1).2
    have h₂ := (abs_le.mp (hψ n (y n) (hy n)).2.1).1
    have h₃ := hmaxφ (y n) (hy n)
    change ψ n z-(φ z+strictTestPenalty z z) ≤ _ at h₁
    change -_ ≤ ψ n (y n)-(φ (y n)+strictTestPenalty z (y n)) at h₂
    have hz0 : strictTestPenalty z z=0 := by simp [strictTestPenalty]
    rw [hz0,add_zero] at h₁
    exact (strictTestPenalty_bound z (y n)).trans (by
      rw [show (2:ℝ)/(n+1:ℝ) = 1/(n+1:ℝ)+1/(n+1:ℝ) by ring]
      linarith)
  have hyt : Tendsto y atTop (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => (2:ℝ)/(n+1:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,one_mul,mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
    filter_upwards [ht.eventually (Iio_mem_nhds (sq_pos_of_pos hε))] with n hn
    exact lt_of_pow_lt_pow_left₀ 2 hε.le ((hdist n).trans_lt hn)
  have hder : Tendsto (fun n => fderiv ℝ (ψ n) (y n)) atTop (𝓝 (jet p r)) := by
    have hΦ' := (hΦ.continuousAt_fderiv (by norm_num)).tendsto.comp hyt
    rw [hdΦ.fderiv] at hΦ'
    rw [Metric.tendsto_nhds] at hΦ' ⊢
    intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (Iio_mem_nhds (half_pos hε)),hΦ' (ε/2) (half_pos hε)] with n h₁ h₂
    calc
      _ ≤ dist (fderiv ℝ (ψ n) (y n)) (fderiv ℝ Φ (y n))+
          dist (fderiv ℝ Φ (y n)) (jet p r) := dist_triangle _ _ _
      _ < ε := by
        have h₃ := (hψ n (y n) (hy n)).2.2
        rw [dist_eq_norm]
        change dist (fderiv ℝ Φ (y n)) (jet p r) < ε/2 at h₂
        linarith
  let p' := fun n => jetMomentum (fderiv ℝ (ψ n) (y n))
  let r' := fun n => jetTime (fderiv ℝ (ψ n) (y n))
  obtain ⟨hp,hr⟩ := jet_injective (jet_coordinates (jet p r))
  have hpt : Tendsto p' atTop (𝓝 p) := by
    simpa only [p',hp,Function.comp_def] using continuous_jetMomentum.continuousAt.tendsto.comp hder
  have hrt : Tendsto r' atTop (𝓝 r) := by
    simpa only [r',hr,Function.comp_def] using continuous_jetTime.continuousAt.tendsto.comp hder
  have hh : ∀ᶠ n in atTop, r' n+H (p' n) (y n).1 ≤ 0 := by
    filter_upwards [hyt.eventually (Metric.ball_mem_nhds z hs)] with n hn
    have hB' : B ∈ 𝓝 (y n) := mem_of_superset (Metric.isOpen_ball.mem_nhds hn)
      Metric.ball_subset_closedBall
    have hloc : IsLocalMax (fun w => u w-ψ n w) (y n) :=
      (hmax n).isLocalMax hB'
    have hd' : HasFDerivAt (ψ n) (jet (p' n) (r' n)) (y n) := by
      dsimp [p',r']
      rw [jet_coordinates]
      exact ((hψ n (y n) (hy n)).1.differentiableAt (by norm_num)).hasFDerivAt
    exact hu.2 (y n) (hBD (hy n)) (ψ n) (hψ n (y n) (hy n)).1
      (p' n) (r' n) hd' (hloc.on D)
  have hHt := hH.continuousAt.tendsto.comp (hpt.prodMk_nhds
    (continuous_fst.continuousAt.tendsto.comp hyt))
  exact le_of_tendsto (hrt.add hHt) hh

theorem c1_subsolution_implies_c2 {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hu : IsSubsolution H D u) : IsC2Subsolution H D u :=
  ⟨hu.1,fun z hz φ hφ => hu.2 z hz φ (hφ.of_le (by norm_num))⟩

theorem c2_supersolution_implies_c1 (X9 : TestSmoothingX9 d)
    {H : Hamiltonian d} (hH : Continuous (Function.uncurry H))
    {D : Set (SpaceTime d)} (hD : IsOpen D) {u : SpaceTime d → ℝ}
    (hu : IsC2Supersolution H D u) :
    IsSupersolution H D u := by
  have hreflect : IsC2Subsolution (reflectedHamiltonian H) D (fun z => -u z) := by
    refine ⟨hu.1.neg,?_⟩
    intro z hz φ hφ p r hd hm
    have hd' := hd.neg
    rw [jet_neg] at hd'
    have hmin : IsLocalMinOn (fun y => u y-(-φ y)) D z := by
      rw [show (fun y => u y-(-φ y)) = fun y => -(-u y-φ y) by funext y; ring]
      exact hm.neg
    have h := hu.2 z hz _ hφ.neg (-p) (-r) hd' hmin
    change r-H (-p) z.1 ≤ 0
    linarith
  have hcont : Continuous (Function.uncurry (reflectedHamiltonian H)) :=
    (hH.comp (continuous_fst.neg.prodMk continuous_snd)).neg
  have h := reflected_supersolution (c2_subsolution_implies_c1 X9 hcont hD hreflect)
  have he : reflectedHamiltonian (reflectedHamiltonian H) = H := by
    funext p x
    simp [reflectedHamiltonian]
  simpa only [he,neg_neg] using h

theorem c1_supersolution_implies_c2 {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hu : IsSupersolution H D u) : IsC2Supersolution H D u :=
  ⟨hu.1,fun z hz φ hφ => hu.2 z hz φ (hφ.of_le (by norm_num))⟩

end FiniteRange.HJ
