import FiniteRange.HJ.TrapLateZero
import FiniteRange.HJ.PoissonGoodVersion

noncomputable section

namespace FiniteRange.HJ

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal Topology NNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The two retained intensities, with R₃=R₂⁴. -/
def twoTypeIntensity (d : ℕ) (R : ℝ) (m : ℕ) : ℝ :=
  if m=2 then (R^d)⁻¹ else if m=3 then ((R^4)^d)⁻¹ else 0

theorem twoTypeIntensity_nonneg {R : ℝ} (hR : 0 ≤ R) (d m : ℕ) :
    0 ≤ twoTypeIntensity d R m := by
  unfold twoTypeIntensity
  split_ifs <;> positivity

theorem twoTypeIntensity_summable (d : ℕ) (R : ℝ) : Summable (twoTypeIntensity d R) := by
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (s := {2,3}) (by simp)
  intro m hm
  simp only [Function.mem_support,twoTypeIntensity] at hm
  by_cases h : m=2
  · simp [h]
  · by_cases h' : m=3
    · simp [h']
    · simp [h,h'] at hm

/-- Choose the structural speed and delay coefficient before selecting
any probability space or law. -/
def trapDelayCp (K : TrapKernel d) : ℝ≥0 :=
  Classical.choose (coerciveTrap_global_moduli K)

def trapDelayCx (K : TrapKernel d) : ℝ≥0 :=
  Classical.choose (Classical.choose_spec (coerciveTrap_global_moduli K))

def trapDelaySpeed (K : TrapKernel d) : ℝ := (trapDelayCp K : ℝ)+1

def trapDelayConstant (K : TrapKernel d) : ℝ :=
  volume.real (Metric.ball (0:Space d) 1)*(trapDelaySpeed K+1)^d

theorem trapDelay_constants_positive (K : TrapKernel d) :
    0 < trapDelaySpeed K ∧ 0 < trapDelayConstant K := by
  have hM : 0 < trapDelaySpeed K := by unfold trapDelaySpeed; positivity
  have hV : 0 < volume.real (Metric.ball (0:Space d) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact ⟨hM,by unfold trapDelayConstant; positivity⟩

theorem trapDelay_choose_scale (K : TrapKernel d) (hd : 1 ≤ d) (tstar ξ : ℝ)
    (hξ : 0 < ξ) :
    ∃ R : ℝ, 2 ≤ R ∧ tstar ≤ R^3 ∧ trapDelayConstant K/R^d ≤ ξ := by
  let C := trapDelayConstant K
  have hC := (trapDelay_constants_positive K).2
  let R := max 2 (max (tstar+1) (C/ξ+1))
  have hR : 2 ≤ R := le_max_left _ _
  have hR' : 1 ≤ R := by linarith
  have hRt : tstar+1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRc : C/ξ+1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hR,?_,?_⟩
  · have hh : R ≤ R^3 := by simpa using pow_le_pow_right₀ hR' (by norm_num : 1 ≤ 3)
    linarith
  · have hh := (div_le_iff₀ hξ).mp (show C/ξ ≤ R by linarith)
    have hpow : R ≤ R^d := by simpa using pow_le_pow_right₀ hR' hd
    apply (div_le_iff₀ (pow_pos (show 0 < R by linarith) d)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hpow hξ.le]

/-- Common constants for the delayed convergence example, uniformly over
the two intensities, their probability spaces, and their Poisson samples. -/
theorem coercive_trap_law_delay (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X3 : ConeComparisonX3 d) (X9 : ApproximationX9 d) (hd : 1 ≤ d)
    (K : TrapKernel d) :
    ∀ (R : ℝ), 2 ≤ R → ∀ Q : TrapPoissonLaw (d := d) μ (twoTypeIntensity d R),
      ∃ S : Ω → Evolution d,
        CauchyFamily (fun ω => coerciveTrap K (Q.points ω)) S ∧
        StandingHypotheses μ (fun ω => coerciveTrap K (Q.points ω)) ∧
        (∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => affineDecrease (S ω) t 0 0) atTop (𝓝 1)) ∧
        μ {ω | ∀ t, 0 < t → t ≤ R^3 → affineDecrease (S ω) t 0 0 = 0} ≥
          ENNReal.ofReal (1-trapDelayConstant K/R^d) := by
  let Cp := trapDelayCp K
  let Cx := trapDelayCx K
  have hLip : ∀ ξ : TrapConfiguration d, LocallyBoundedTypes ξ →
      (∀ x, LipschitzWith Cp (fun p => coerciveTrap K ξ p x)) ∧
      ∀ p, LipschitzWith Cx (coerciveTrap K ξ p) :=
    Classical.choose_spec (Classical.choose_spec (coerciveTrap_global_moduli K))
  let M := trapDelaySpeed K
  let V := volume.real (Metric.ball (0:Space d) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  have hM : 0 < M := (trapDelay_constants_positive K).1
  let C := trapDelayConstant K
  have hC : 0 < C := (trapDelay_constants_positive K).2
  intro R hR Q
  have hR0 : 0 < R := by linarith
  obtain ⟨hstand,hbound⟩ := coerciveTrap_standing K Q
  have hm : UniformMomentumModulus (fun ω => coerciveTrap K (Q.points ω)) := by
    intro P hP
    obtain ⟨C,hC,θ,hl,hs⟩ := hstand.regularity P hP
    exact ⟨linearModulus C hC,θ,hl,hs⟩
  obtain ⟨S,hS⟩ := coercive_CauchyFamily X1 X2 X9 _ hstand.randomField.2
    hstand.coercivity hm (fun P hP => ⟨P+1,by linarith,hbound P hP⟩)
  have hhigh : ∀ᵐ ω ∂μ, ∀ j > 3, Q.points ω j=∅ := by
    rw [ae_all_iff]
    intro j
    by_cases h : j > 3
    · have hn : twoTypeIntensity d R j=0 := by
        simp [twoTypeIntensity,show j≠2 by omega,show j≠3 by omega]
      exact (poisson_zero_type_ae Q j (by omega) hn).mono fun ω hw _ => hw
    · exact ae_of_all _ fun _ h' => (h h').elim
  have hthree : ∀ᵐ ω ∂μ, (Q.points ω 3).Nonempty :=
    poisson_positive_type_ae Q hd 3 (by norm_num) (by simp [twoTypeIntensity]; positivity)
  refine ⟨S,hS,hstand,?_,?_⟩
  · filter_upwards [hthree,hhigh] with ω h₃ h₄
    exact coerciveTrap_limit3 K (Q.locallyBounded ω) (hS.solves ω) h₃ h₄
  let B := Metric.ball (0:Space d) (M*R^3+1)
  let E := {ω | (Q.points ω 3 ∩ B).Nonempty}
  have hB : MeasurableSet B := measurableSet_ball
  have hEm : MeasurableSet E := by
    have he : E = {ω | Q.count ω 3 B ≠ 0} := by
      ext ω
      exact (Q.hit_count ω 3 B hB).symm
    rw [he]
    exact (Q.count_measurable 3 B hB (measurableSet_singleton 0)).compl
  have hprob : μ E ≤ ENNReal.ofReal (C/R^d) := by
    have hh := poisson_hit_bound Q (m := 3) (by norm_num)
      (twoTypeIntensity_nonneg hR0.le d 3) hB measure_ball_lt_top
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold B
    rw [trap_ball_volume_real _ (by positivity),twoTypeIntensity]
    simp only [show (3:ℕ) ≠ 2 by decide,if_false,if_true]
    have hrad : M*R^3+1 ≤ (M+1)*R^3 := by nlinarith [pow_le_pow_right₀ (by linarith : 1≤R) (by norm_num : 1≤3)]
    have hrad' := pow_le_pow_left₀ (by positivity : 0 ≤ M*R^3+1) hrad d
    calc
      _ ≤ ((R^4)^d)⁻¹*(((M+1)*R^3)^d*V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrad' hV.le) (by positivity)
      _ = _ := by change _ = V*(M+1)^d/R^d; rw [mul_pow,pow_right_comm R 3 d,pow_right_comm R 4 d]; field_simp
  obtain ⟨L,A,hL,hA,hsp,htm⟩ := hS.bound 0 le_rfl
  have hgood : ∀ᵐ ω ∂μ, ω ∉ E →
      ∀ t, 0 < t → t ≤ R^3 → affineDecrease (S ω) t 0 0=0 := by
    filter_upwards [hhigh] with ω hω hbad
    obtain ⟨hp,hx⟩ := hLip _ (Q.locallyBounded ω)
    exact coerciveTrap_zero_before X3 K (Q.locallyBounded ω) (hS.solves ω)
      (Cp := Cp) (Cx := Cx) hp hx hL (hsp ω _ (plane_lipschitz (by simp))) hM
      (by change (trapDelayCp K : ℝ) ≤ trapDelayCp K + 1; linarith)
      (fun x hx' => coerciveTrap_zero_field K (Q.locallyBounded ω) (by positivity) hbad hω x hx')
  let G := {ω | ∀ t, 0 < t → t ≤ R^3 → affineDecrease (S ω) t 0 0=0}
  have hsub : μ Eᶜ ≤ μ G := by
    apply measure_mono_ae
    filter_upwards [hgood] with ω hw hE
    exact hw hE
  change ENNReal.ofReal (1-C/R^d) ≤ μ G
  apply le_trans _ hsub
  rw [measure_compl hEm (measure_ne_top μ _),measure_univ]
  rw [ENNReal.ofReal_sub 1 (div_nonneg hC.le (pow_nonneg hR0.le _)),ENNReal.ofReal_one]
  exact tsub_le_tsub_left hprob 1

end FiniteRange.HJ
