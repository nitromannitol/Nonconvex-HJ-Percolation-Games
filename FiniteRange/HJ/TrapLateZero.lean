import FiniteRange.HJ.TrapCoerciveExample
import FiniteRange.HJ.TrapProbability

noncomputable section

namespace FiniteRange.HJ

open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {intensity : ℕ → ℝ}

/-- Zero-intensity marks have no points almost surely, simultaneously
over every spatial location. -/
theorem poisson_zero_type_ae (Q : TrapPoissonLaw (d := d) μ intensity) (m : ℕ)
    (hm : 2 ≤ m) (hzero : intensity m=0) :
    ∀ᵐ ω ∂μ, Q.points ω m = ∅ := by
  have h : ∀ n : ℕ, ∀ᵐ ω ∂μ, ¬ (Q.points ω m ∩ Metric.ball (0 : Space d) (n:ℝ)).Nonempty := by
    intro n
    have hh := poisson_hit_bound Q hm (by rw [hzero]) measurableSet_ball
      (measure_ball_lt_top (x := (0:Space d)) (r := (n:ℝ)))
    rw [hzero,zero_mul,ENNReal.ofReal_zero] at hh
    rw [ae_iff,show {ω | ¬ ¬ (Q.points ω m ∩ Metric.ball (0:Space d) (n:ℝ)).Nonempty} =
      {ω | (Q.points ω m ∩ Metric.ball (0:Space d) (n:ℝ)).Nonempty} by ext ω; simp]
    exact le_antisymm hh zero_le
  filter_upwards [ae_all_iff.mpr h] with ω hw
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact hw n ⟨x,hx,by simpa [Metric.mem_ball] using hn⟩

omit [IsProbabilityMeasure μ] in
/-- Positive intensity supplies a point within some finite radius almost
surely. The unit-ball volume and d≥1 make the void probabilities vanish. -/
theorem poisson_positive_type_ae (Q : TrapPoissonLaw (d := d) μ intensity)
    (hd : 1 ≤ d) (m : ℕ) (hm : 2 ≤ m) (hIntensity : 0 < intensity m) :
    ∀ᵐ ω ∂μ, (Q.points ω m).Nonempty := by
  let V := volume.real (Metric.ball (0 : Space d) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  rw [ae_iff]
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) := hε
  let r := max 1 (1/((ε:ℝ)*intensity m*V))
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hpow : r ≤ r^d := by simpa using pow_le_pow_right₀ hr1 hd
  have hprod : 1 ≤ (ε:ℝ)*intensity m*V*r^d := by
    have hden : 0 < (ε:ℝ)*intensity m*V := by positivity
    have hh := (div_le_iff₀ hden).mp (le_max_right 1 (1/((ε:ℝ)*intensity m*V)))
    nlinarith [mul_le_mul_of_nonneg_left hpow hden.le]
  have hExp : Real.exp (-(intensity m*(r^d*V))) ≤ ε := by
    have hpos : 0 < intensity m*(r^d*V) := by positivity
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (intensity m*(r^d*V))
    nlinarith [mul_le_mul_of_nonneg_left h hε'.le]
  have hb : μ {ω | ¬ (Q.points ω m).Nonempty} ≤
      μ {ω | ¬ (Q.points ω m ∩ Metric.ball (0 : Space d) r).Nonempty} :=
    measure_mono fun ω hw hbad => hw (Set.Nonempty.mono inter_subset_left hbad)
  rw [poisson_void Q hm measurableSet_ball measure_ball_lt_top,
    trap_ball_volume_real _ hr] at hb
  simpa using hb.trans (ENNReal.ofReal_le_ofReal hExp)

/-- On the absence event for type three and all higher types, the added
coercive profile still has H(0,x)=0 throughout the required ball. -/
theorem coerciveTrap_zero_field (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) {R : ℝ} (_hR : 0 ≤ R)
    (hthree : ¬ (ξ 3 ∩ Metric.ball (0:Space d) (R+1)).Nonempty)
    (hhigh : ∀ j > 3, ξ j = ∅) (x : Space d) (hx : ‖x‖ ≤ R) :
    coerciveTrap K ξ 0 x = 0 := by
  rw [coerciveTrap_small_momentum K ξ (by simp)]
  unfold trapHamiltonian
  have he : (fun y => K.φ (x-y)*trapMomentum (largestType ξ y) (0 : Space d)) = fun _ => 0 := by
    funext y
    by_cases hy : ‖x-y‖ < 1/8
    · have hB : ∀ j ∈ nearbyTypes ξ y (1/4), j ≤ 2 := by
        intro j hj
        obtain ⟨hj,z,hz,hzy⟩ := hj
        by_contra! hh
        by_cases h3 : j=3
        · subst j
          apply hthree
          refine ⟨z,hz,?_⟩
          rw [Metric.mem_ball,dist_zero_right]
          have h₁ := norm_add_le (z-y) (y-x)
          have h₂ := norm_add_le (z-x) x
          rw [show z-y+(y-x)=z-x by abel,norm_sub_rev y x] at h₁
          rw [sub_add_cancel] at h₂
          linarith
        · rw [hhigh j (by omega)] at hz
          exact hz.elim
      have hj := (largestType_le_iff hξ y 2).mpr hB
      have hm : largestType ξ y = 0 ∨ largestType ξ y = 2 := by
        by_cases hn : (nearbyTypes ξ y (1/4)).Nonempty
        · obtain ⟨j,hj'⟩ := hn
          have h₁ := le_csSup (hξ y _) hj'
          have h₂ : 2 ≤ j := hj'.1
          exact Or.inr (le_antisymm hj (h₂.trans h₁))
        · left
          unfold largestType
          rw [Set.not_nonempty_iff_eq_empty.mp hn]
          simp
      rcases hm with hm | hm <;> rw [hm,trapMomentum_flat (by simp),
        trapOscillator_even (by decide),mul_zero]
    · rw [K.outside _ (le_of_not_gt hy),zero_mul]
  rw [he,integral_zero]

/-- A common cone speed from the structural bounds. If H(0,x)=0 throughout
its initial spatial base, the actual evolution of the zero plane is
exactly zero at the vertex. -/
theorem coerciveTrap_zero_before (X3 : ConeComparisonX3 d)
    (K : TrapKernel d) {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ)
    {S : Evolution d} (hS : SolvesCauchy (coerciveTrap K ξ) S)
    {Cp Cx : ℝ≥0}
    (hp : ∀ x, LipschitzWith Cp (fun p => coerciveTrap K ξ p x))
    (hx : ∀ p, LipschitzWith Cx (coerciveTrap K ξ p))
    {L : ℝ} (hL : 0 ≤ L) (hsp : ∀ t ≥ 0, SpatialLipschitz L (S t (plane 0)))
    {M t₂ : ℝ} (hM : 0 < M) (hMp : (Cp:ℝ) ≤ M)
    (hfield : ∀ x, ‖x‖ ≤ M*t₂ → coerciveTrap K ξ 0 x = 0) :
    ∀ t, 0 < t → t ≤ t₂ → affineDecrease S t 0 0 = 0 := by
  intro t ht ht₂
  let H := coerciveTrap K ξ
  let u : SpaceTime d → ℝ := fun z => S z.2 (plane 0) z.1
  let w : SpaceTime d → ℝ := fun _ => 0
  have hplane : UniformContinuous (plane (0 : Space d)) :=
    spatialLipschitz_uniformContinuous le_rfl (plane_lipschitz (by simp))
  have hu := hS _ hplane
  have huc : ContinuousOn u (closedCone (0:Space d) t M) :=
    (hu.2.2 t ht.le).continuousOn.mono (closedCone_subset_closedStrip 0 t M)
  have hwc : ContinuousOn w (closedCone (0:Space d) t M) := continuousOn_const
  have ho := isOpen_openCone (0:Space d) t M
  have hsub := subsolution_restrict_open hu.1.2.1 ho (openCone_subset_positiveTime 0 t M)
  have hsup := supersolution_restrict_open hu.1.2.2 ho (openCone_subset_positiveTime 0 t M)
  have hzero : ∀ z ∈ openCone (0:Space d) t M, H 0 z.1=0 := by
    intro z hz
    apply hfield
    have hh : ‖z.1-0‖ < M*(t-z.2) := hz.2.2
    rw [sub_zero] at hh
    nlinarith [mul_nonneg hM.le hz.1.le,mul_le_mul_of_nonneg_left ht₂ hM.le]
  have hwsub : IsSubsolution H (openCone (0:Space d) t M) w := by
    apply subsolution_of_classical ho continuousOn_const
    intro z hz
    refine ⟨0,0,?_,by simp [hzero z hz]⟩
    have he : jet (0:Space d) 0 = 0 := by apply ContinuousLinearMap.ext; intro y; simp [jet_apply,plane]
    rw [he]
    exact hasFDerivAt_const (0:ℝ) z
  have hwsup : IsSupersolution H (openCone (0:Space d) t M) w := by
    apply supersolution_of_classical ho continuousOn_const
    intro z hz
    refine ⟨0,0,?_,by simp [hzero z hz]⟩
    have he : jet (0:Space d) 0 = 0 := by apply ContinuousLinearMap.ext; intro y; simp [jet_apply,plane]
    rw [he]
    exact hasFDerivAt_const (0:ℝ) z
  have hLip : ∀ y p q, ‖p‖ ≤ L → ‖q‖ ≤ L → |H p y-H q y| ≤ M*‖p-q‖ := by
    intro y p q _ _
    have hh := (hp y).dist_le_mul p q
    rw [Real.dist_eq,dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hMp (norm_nonneg _))
  let θ := linearModulus Cx Cx.property
  have hmod : ∀ y z p, ‖p‖ ≤ L → |H p y-H p z| ≤ θ ‖y-z‖ := by
    intro y z p _
    have hh := (hx p).dist_le_mul y z
    rw [Real.dist_eq,dist_eq_norm] at hh
    exact hh
  have husp : ∀ z ∈ openCone (0:Space d) t M, SpatialLipschitz L (fun y => u (y,z.2)) :=
    fun z hz => hsp z.2 hz.1.le
  have hwsp : ∀ z ∈ openCone (0:Space d) t M, SpatialLipschitz L (fun y => w (y,z.2)) := by
    intro z hz x y
    change |(0:ℝ)-0| ≤ _
    simpa using mul_nonneg hL (norm_nonneg (x-y))
  have hbase : ∀ y, u (y,0)=w (y,0) := by
    intro y
    have hh := hu.2.1 y
    change u (y,0)=plane 0 y at hh
    rw [hh]
    simp [plane,w]
  have hcont := (coerciveTrap_contDiff K hξ).continuous
  have h₁ := cone_comparison_of_projection X3 ht hM hL le_rfl hcont hLip θ hmod
    huc hwc hsub hwsup husp hwsp (fun y _ => (hbase y).le)
  have h₂ := cone_comparison_of_projection X3 ht hM hL le_rfl hcont hLip θ hmod
    hwc huc hwsub hsup hwsp husp (fun y _ => (hbase y).ge)
  have he : S t (plane (0 : Space d)) 0=0 := le_antisymm h₁ h₂
  simp [affineDecrease,decrease,plane,he]

end FiniteRange.HJ
