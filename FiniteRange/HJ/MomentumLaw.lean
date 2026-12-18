import FiniteRange.HJ.MomentumSmoothing
import FiniteRange.HJ.LocalLaw
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory ProbabilityTheory

variable {d : ℕ} {Ω : Type*}

/-- The actual convolution satisfies H1 with deterministic, possibly
kernel-dependent momentum Lipschitz constants. Spatial moduli are
chosen on the enlarged original momentum balls. -/
theorem smoothMomentum_regular {ε : ℝ} (K : MomentumKernel d ε) (_hε : 0 < ε) (hε1 : ε ≤ 1)
    {H : Ω → Hamiltonian d} (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (hm : UniformMomentumModulus H) (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A) :
    UniformRegularity (fun ω => smoothMomentum K (H ω)) := by
  intro P hP
  obtain ⟨A,hA,hbound⟩ := hb (P+1) (by linarith)
  obtain ⟨θp,θx,hp,hx⟩ := hm (P+1) (by linarith)
  let C := A*(∫ y, ‖fderiv ℝ K.φ y‖)
  have hC : 0 ≤ C := mul_nonneg hA (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨C,hC,θx,?_,?_⟩
  · intro ω x p q hp hq
    have hh := smoothMomentum_momentum_lipschitz K (hc ω) (P := P) hA
      (fun p x hp => hbound ω p x (hp.trans (by linarith))) x
    have hpp : p ∈ Metric.closedBall (0 : Space d) P := by simpa [Metric.mem_closedBall] using hp
    have hqq : q ∈ Metric.closedBall (0 : Space d) P := by simpa [Metric.mem_closedBall] using hq
    have h := hh.dist_le_mul p hpp q hqq
    rw [Real.dist_eq,dist_eq_norm] at h
    exact h
  · intro ω x y p hp
    exact smoothMomentum_spatial K (hc ω) θx
      (fun x y p hp => hx ω x y p (hp.trans (by linarith))) p x y hp

/-- The sample continuity consequence of the deterministic local moduli. -/
theorem uniformRegularity_continuous {H : Ω → Hamiltonian d} (h : UniformRegularity H) (ω : Ω) :
    Continuous (Function.uncurry (H ω)) := by
  rw [continuous_iff_continuousAt]
  intro z
  let P := ‖z.1‖+1
  have hP : 1 ≤ P := by dsimp [P]; linarith [norm_nonneg z.1]
  obtain ⟨C,hC,θ,hp,hx⟩ := h P hP
  apply Metric.continuousAt_iff.mpr
  intro η hη
  obtain ⟨δ,hδ,hθ⟩ := Metric.continuousAt_iff.mp θ.continuousAtZero (η/2) (half_pos hη)
  let r := min 1 (min δ (η/(2*(C+1))))
  have hr : 0 < r := lt_min zero_lt_one (lt_min hδ (by positivity))
  refine ⟨r,hr,?_⟩
  intro w hw
  have hpw : ‖w.1-z.1‖ < r := by
    rw [← dist_eq_norm]
    exact (le_max_left _ _).trans_lt hw
  have hxw : ‖w.2-z.2‖ < r := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt hw
  have hwP : ‖w.1‖ ≤ P := by
    have hh := norm_le_norm_sub_add w.1 z.1
    dsimp [P]
    linarith [hpw.trans_le (min_le_left _ _)]
  have hzP : ‖z.1‖ ≤ P := by dsimp [P]; linarith
  have hθ' := hθ (show dist ‖w.2-z.2‖ 0 < δ by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    exact hxw.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  rw [θ.atZero,Real.dist_eq,sub_zero,abs_of_nonneg (θ.nonneg _ (norm_nonneg _))] at hθ'
  have h₁ := hp ω w.2 w.1 z.1 hwP hzP
  have h₂ := hx ω w.2 z.2 z.1 hzP
  have h₃ := abs_sub_le (H ω w.1 w.2) (H ω z.1 w.2) (H ω z.1 z.2)
  have hp' := (lt_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp
    (hpw.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.dist_eq]
  change |H ω w.1 w.2-H ω z.1 z.2| < η
  nlinarith [norm_nonneg (w.1-z.1)]

theorem smoothMomentum_uniformCoercive {ε : ℝ} (K : MomentumKernel d ε) (hε : 0 < ε)
    {H : Ω → Hamiltonian d} (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (hcoer : UniformCoercivity H) :
    UniformCoercivity (fun ω => smoothMomentum K (H ω)) := by
  intro a
  obtain ⟨R,hR,hc'⟩ := hcoer a
  exact ⟨R+ε,by positivity,fun ω p x hp => smoothMomentum_coercive K (hc ω) (hc' ω) p x hp⟩

theorem smoothMomentum_uniformBound {ε : ℝ} (K : MomentumKernel d ε) (_hε : 0 < ε) (hε1 : ε ≤ 1)
    {H : Ω → Hamiltonian d} (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A) (P : ℝ) (hP : 1 ≤ P) :
    ∃ A ≥ 0, MomentumBound (fun ω => smoothMomentum K (H ω)) P A := by
  obtain ⟨A,hA,hbound⟩ := hb (P+1) (by linarith)
  refine ⟨A,hA,?_⟩
  intro ω p x hp
  exact abs_le.mpr (smoothMomentum_bound K (hc ω) (a := -A) (b := A)
    (fun y hy => abs_le.mp (hbound ω (p-y) x ((norm_sub_le _ _).trans (by linarith)))))

/-- Every smoothed observation is measurable with respect to the original
field at the identical spatial point. Smoothing adds no spatial range. -/
theorem smoothMomentum_measurable_restriction {ε : ℝ} (K : MomentumKernel d ε)
    {H : Ω → Hamiltonian d} (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    {E : Set (Space d)} (x p : Space d) (hx : x ∈ E) :
    @Measurable Ω ℝ (restrictionSigma H E) inferInstance
      (fun ω => smoothMomentum K (H ω) p x) := by
  let P := ‖p‖+ε
  let F : Ω → C(NormBall d P,ℝ) := fun ω =>
    ⟨fun q => H ω q x,(hc ω).comp (continuous_subtype_val.prodMk continuous_const)⟩
  have hf : ∀ q : NormBall d P,
      @Measurable Ω ℝ (restrictionSigma H E) inferInstance (fun ω => F ω q) :=
    fun q => measurable_restriction_eval H (q : Space d) hx
  have hg : ∀ ω ω', |smoothMomentum K (H ω) p x-smoothMomentum K (H ω') p x| ≤
      dist (F ω) (F ω') := by
    intro ω ω'
    apply smoothMomentum_difference K (hc ω) (hc ω')
    intro y hy
    let q : NormBall d P := ⟨p-y,(norm_sub_le _ _).trans (by dsimp [P]; linarith)⟩
    have hh := ContinuousMap.dist_apply_le_dist (f := F ω) (g := F ω') q
    change dist (H ω (p-y) x) (H ω' (p-y) x) ≤ _ at hh
    simpa only [Real.dist_eq] using hh
  exact @measurable_restriction_functional (NormBall d P) Ω _ _ _ (restrictionSigma H E)
    F hf _ hg

theorem smoothMomentum_restriction_le {ε : ℝ} (K : MomentumKernel d ε)
    {H : Ω → Hamiltonian d} (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (E : Set (Space d)) :
    restrictionSigma (fun ω => smoothMomentum K (H ω)) E ≤ restrictionSigma H E := by
  apply iSup_le
  intro p
  apply iSup_le
  intro x
  rw [← measurable_iff_comap_le]
  exact smoothMomentum_measurable_restriction K hc (x : Space d) p x.property

variable [MeasurableSpace Ω]

theorem smoothMomentum_measurable {ε : ℝ} (K : MomentumKernel d ε)
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H) :
    Measurable (fun ω => smoothMomentum K (H ω)) := by
  apply measurable_pi_lambda
  intro p
  apply measurable_pi_lambda
  intro x
  have hle : restrictionSigma H univ ≤ ‹MeasurableSpace Ω› := by
    apply iSup_le
    intro p
    apply iSup_le
    intro y
    have hh : Measurable (fun ω => H ω p) := (measurable_pi_apply p).comp hH.1
    exact measurable_iff_comap_le.mp ((measurable_pi_apply (y : Space d)).comp hh)
  exact (smoothMomentum_measurable_restriction K hH.2 x p (Set.mem_univ _)).mono hle le_rfl

theorem smoothMomentum_finiteRange {ε : ℝ} (K : MomentumKernel d ε)
    {μ : Measure Ω} {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H)
    (hd : FiniteRangeDependence μ H) :
    FiniteRangeDependence μ (fun ω => smoothMomentum K (H ω)) := by
  obtain ⟨ρ,hρ,hind⟩ := hd
  refine ⟨ρ,hρ,?_⟩
  intro E F hE hF hsep
  have hh := hind E F hE hF hsep
  rw [Indep_iff] at hh ⊢
  intro A B hA hB
  exact hh A B (smoothMomentum_restriction_le K hH.2 E _ hA)
    (smoothMomentum_restriction_le K hH.2 F _ hB)

theorem smoothMomentum_stationary {ε : ℝ} (K : MomentumKernel d ε)
    {μ : Measure Ω} {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H)
    (hstat : Stationary μ H) :
    Stationary μ (fun ω => smoothMomentum K (H ω)) := by
  intro a
  let F := Sum.elim H (fun ω => translatedHamiltonian (H ω) a)
  let m := MeasurableSpace.comap F inferInstance
  have hF : @ContinuousRandomField d (Ω ⊕ Ω) m F := sum_translatedField_continuous hH a
  have hm := @smoothMomentum_measurable d (Ω ⊕ Ω) m ε K F hF
  have h₁ := smoothMomentum_measurable K hH
  have htrans : ContinuousRandomField (fun ω => translatedHamiltonian (H ω) a) :=
    ⟨translatedField_measurable hH a,fun ω =>
      (hH.2 ω).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))⟩
  have h₂ := smoothMomentum_measurable K htrans
  have he : (fun ω p x => smoothMomentum K (H ω) p (x+a)) =
      fun ω => smoothMomentum K (translatedHamiltonian (H ω) a) := rfl
  rw [he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply h₂ hA,Measure.map_apply h₁ hA]
  exact (measure_eq_of_sum_field_event hH.1 (translatedField_measurable hH a)
    (hstat a).symm (E := {ω | smoothMomentum K (F ω) ∈ A}) (hm hA)).symm

/-- The countable approximation family for G10, with common deterministic
ball bounds and common coercivity across every kernel. -/
theorem momentum_approximants (X9 : KernelX9 d) {μ : Measure Ω}
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H)
    (hm : UniformMomentumModulus H) (hcoer : UniformCoercivity H)
    (hstat : Stationary μ H) (hdep : FiniteRangeDependence μ H)
    (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A) :
    ∃ G : ℕ → Ω → Hamiltonian d,
      (∀ j, StandingHypotheses μ (G j)) ∧
      UniformCoercivity (fun s : ℕ × Ω => G s.1 s.2) ∧
      (∀ P ≥ 1, ∃ A ≥ 0, ∀ j, MomentumBound (G j) P A) ∧
      ∀ P ≥ 1, ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Filter.Tendsto e Filter.atTop (nhds 0) ∧
        ∀ j ω p x, ‖p‖ ≤ P → |G j ω p x-H ω p x| ≤ e j := by
  let ε : ℕ → ℝ := fun j => 1/(j+1:ℝ)
  have hε : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hε1 : ∀ j, ε j ≤ 1 := by
    intro j
    dsimp [ε]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  let K : ∀ j, MomentumKernel d (ε j) := fun j => Classical.choice (X9 (ε j) (hε j))
  let G : ℕ → Ω → Hamiltonian d := fun j ω => smoothMomentum (K j) (H ω)
  have hreg : ∀ j, UniformRegularity (G j) :=
    fun j => smoothMomentum_regular (K j) (hε j) (hε1 j) hH.2 hm hb
  refine ⟨G,?_,?_,?_,?_⟩
  · intro j
    exact ⟨⟨smoothMomentum_measurable (K j) hH,uniformRegularity_continuous (hreg j)⟩,hreg j,
      smoothMomentum_uniformCoercive (K j) (hε j) hH.2 hcoer,
      smoothMomentum_stationary (K j) hH hstat,smoothMomentum_finiteRange (K j) hH hdep⟩
  · intro a
    obtain ⟨R,hR,hRa⟩ := hcoer a
    refine ⟨R+1,by positivity,?_⟩
    intro s p x hp
    exact smoothMomentum_coercive (K s.1) (hH.2 s.2) (hRa s.2) p x
      ((add_le_add_right (hε1 s.1) R).trans hp)
  · intro P hP
    obtain ⟨A,hA,hbound⟩ := hb (P+1) (by linarith)
    refine ⟨A,hA,?_⟩
    intro j ω p x hp
    exact abs_le.mpr (smoothMomentum_bound (K j) (hH.2 ω) (a := -A) (b := A)
      (fun y hy => abs_le.mp (hbound ω (p-y) x ((norm_sub_le _ _).trans (by linarith [hε1 j])))))
  · intro P hP
    obtain ⟨θp,θx,hp,hx⟩ := hm (P+1) (by linarith)
    have hεt : Filter.Tendsto ε Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun j => θp (ε j),fun j => θp.nonneg _ (hε j).le,?_,?_⟩
    · simpa only [θp.atZero,Function.comp_def] using θp.continuousAtZero.tendsto.comp hεt
    · intro j ω p x hq
      exact smoothMomentum_error (K j) (hε j) (hH.2 ω) θp
        (fun x p q hp' hq' => hp ω x p q (hp'.trans (by linarith [hε1 j]))
          (hq'.trans (by linarith [hε1 j]))) p x hq

end FiniteRange.HJ
