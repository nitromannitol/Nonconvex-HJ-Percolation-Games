import FiniteRange.Shared.RayParameters
import FiniteRange.Shared.BoundaryBody
import FiniteRange.HJ.RayProbability

/-! HJ A9, combining one short-time estimate for the whole tangent ball
with an independent trial for each rounded point on a ray. -/
open Filter Set Metric MeasureTheory ProbabilityTheory Real
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d N l : ℕ} {H : Ω → Hamiltonian d} {S : Ω → Evolution d} {p e : Space d}
  {C M P m r δ τ β a c g π₀ ε ρ : ℝ}

theorem ray_initial (h : AffineLaw μ (affineField S)) (hl : l ≠ 0)
    (hH : Measurable H) (hloc : PlaneLocal S H P M)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hN : 1 ≤ N) (hM : 0 < M) (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hτ : 0 < τ) (hτδ : τ < δ) (hβ : 0 < β) (hm : 0 < m) (hC : 0 ≤ C)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ P)
    (hQ : ∀ ξ : Space d, ‖ξ-(p+r•e)‖ ≤ r-r*δ → ‖ξ‖ ≤ P)
    (hgap : r*M^2*τ < δ*β) (hc : a-g/4 < c)
    (hderr : (r*δ)*(16*(N:ℝ)*M+3*M+1) ≤ g/8)
    (hround : C*(M*δ+sqrt (8*(N:ℝ)*M*δ*(16*(N:ℝ)*M+1))+m) ≤ g/8)
    (hsp : ∀ T > 0, ∀ ω x z,
      |affineDecrease (S ω) T x p-affineDecrease (S ω) T z p| ≤ C*‖x-z‖/T)
    (hsub : ∀ ξ ∈ closedBall (p+r•e) (r-r*δ), levelU μ hl (affineField S) ξ < c-β)
    (hg : 0 < g) (hπ : π₀ ≤ 1) (hε : 0 < ε)
    (hcnt : (10*M*(d+1 : ℝ)/m + 1)^d * (N:ℝ)^d * (1-π₀)^N ≤ ε)
    (hfreq : ∃ᶠ T : ℝ in atTop, π₀ < μ.real {ω | affineDecrease (S ω) T 0 p < a-g}) :
    ∃ᶠ s in atTop, contactProb μ (fun ω => affineDecrease (S ω)) M P c
      (r*δ) (p+(r*δ)•e) s 0 ≤ 2*ε := by
  let Q := closedBall (p+r•e) (r-r*δ)
  let B := 10*(N:ℝ)*M/τ
  let E := fun t => {ω | ∃ u ≥ t, ∃ x : Space d, ‖x‖ ≤ B*u^(1:ℝ) ∧
    ∃ q : Q, c-β < affineDecrease (S ω) u x q}
  have hE : LogTail l (fun t => μ.real (E t)) := h.upper_later hl (isCompact_closedBall _ _)
    (continuous_const (y := c-β)) (fun q => hsub q q.property)
    (by unfold B; positivity : 0 ≤ B) zero_le_one
  have hshort : ∀ᶠ T : ℝ in atTop, μ.real (E (τ*T)) < ε :=
    ((tendsto_const_mul_atTop_of_pos hτ).mpr tendsto_id).eventually (Rapid.vanish hE (logPower_tendsto hl) hε)
  have ht : Tendsto (fun T : ℝ => 5*(N:ℝ)*T) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by positivity)).mpr tendsto_id
  refine ht.frequently ?_
  refine (hfreq.and_eventually (hshort.and ((eventually_gt_atTop 0).and
    (eventually_gt_atTop (ρ/(2*M)))))).mono ?_
  rintro T ⟨hlo,hs,hT,hρ⟩
  have hsep : ρ < 2*M*T := (div_lt_iff₀' (by positivity)).mp hρ
  let A := fun x => {ω | a-g/2 < affineDecrease (S ω) T x p}
  have hA (x) : MeasurableSet[restrictionSigma H (closedBall x (M*T))] (A x) :=
    hloc p hp T hT x _
  have hpr (x) : μ.real (A x) ≤ 1-π₀ := by
    have heq : μ.real (A x) = μ.real (A 0) :=
      congrArg ENNReal.toReal (h.stationary p T hT x (Ioi (a-g/2)) measurableSet_Ioi)
    have hle : restrictionSigma H (closedBall 0 (M*T)) ≤ ‹MeasurableSpace Ω› := by
      apply iSup_le
      intro q
      apply iSup_le
      intro z
      rw [← measurable_iff_comap_le]
      exact (measurable_pi_apply z.val).comp ((measurable_pi_apply q).comp hH)
    have hle' : π₀ ≤ μ.real (A 0)ᶜ :=
      hlo.le.trans (measureReal_mono (fun ω hω hω' => by
        change affineDecrease (S ω) T 0 p < a-g at hω
        change a-g/2 < affineDecrease (S ω) T 0 p at hω'
        linarith) (measure_ne_top _ _))
    rw [probReal_compl_eq_one_sub (hle _ (hA 0))] at hle'
    linarith
  obtain ⟨s,hcard,hcov⟩ := ray_grid (d := d) hM hm hN hT
  let F := fun y₀ => {ω | ∀ j < N, ω ∈ A (y₀+(4*((j+1:ℕ):ℝ)*M*T)•e)}
  have hF (y₀) : μ.real (F y₀) ≤ (1-π₀)^N :=
    ray_trials_probability hM hT hsep y₀ e he hdep A hA (sub_nonneg.mpr hπ) hpr N
  let G := {ω | ∃ y₀ ∈ s, ω ∈ F y₀}
  have hG : μ.real G ≤ ε := (cover_probability (E := F) s (fun _ hω => hω)
    (fun y₀ _ => hF y₀)).trans ((mul_le_mul_of_nonneg_right hcard
      (pow_nonneg (sub_nonneg.mpr hπ) N)).trans hcnt)
  change μ.real (contactEvent _ _ _ _ _ _ _ _) ≤ 2*ε
  refine le_trans (measureReal_mono (s₂ := E (τ*T) ∪ G) ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (by linarith))
  rintro ω ⟨y,hy,hy'⟩
  rw [hjScale,dist_zero_right,show M*(5*(N:ℝ)*T) = 5*(N:ℝ)*M*T by ring] at hy
  rw [hjScale,show M*(5*(N:ℝ)*T) = 5*(N:ℝ)*M*T by ring,
    show contactSlope (r*δ) 0 = 2*r*δ by simp [contactSlope]; ring] at hy'
  by_cases hω : ω ∈ E (τ*T)
  · exact Or.inl hω
  obtain ⟨y₀,hy₀,hyy⟩ := hcov y hy
  refine Or.inr ⟨y₀,hy₀,ray_observations_rounded hN hM hr hδ hδ1 hτ hτδ hT hβ hm.le hC
    he hp hQ hgap hc hderr hround hyy (hsp T hT ω) hy' ?_⟩
  intro z hz ξ hξ
  apply le_of_not_gt
  intro hξ'
  apply hω
  refine ⟨τ*T,le_rfl,y+z,?_,⟨ξ,by rwa [mem_closedBall,dist_eq_norm]⟩,hξ'⟩
  rw [rpow_one,show B*(τ*T) = 10*(N:ℝ)*M*T by unfold B; field_simp]
  linarith [norm_add_le y z]

end FiniteRange.HJ
