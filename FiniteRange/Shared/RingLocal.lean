import FiniteRange.Shared.RingTest

/-! HJ G4 locality. A family uses only its surrounding closed ring.
Previous families fit inside the inner dependence gap. -/
open Set Filter Metric ProbabilityTheory MeasureTheory Real
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω} {H : Ω → Hamiltonian d}
  {J M R ρ a : ℝ} {y z : Space d}

theorem shell_region (hM : 1 ≤ M) (hJ : 1 ≤ J) (hR : 0 < R)
    (hz : z ∈ shell d J) :
    closedBall (y + R • z) (M * (1/(8*M)*‖R • z‖)) ⊆
      ring y (7/(8*J)) (9*J/8) R := by
  have hm := zero_lt_one.trans_le hM
  have hj := zero_lt_one.trans_le hJ
  intro x hx
  have hh := mem_closedBall.mp hx
  rw [← mul_assoc,show M*(1/(8*M)) = 1/8 by field_simp] at hh
  have hu : dist (y + R • z) y = ‖R • z‖ := by rw [dist_eq_norm,add_sub_cancel_left]
  have hlo := mul_le_mul_of_nonneg_left hz.1 hR.le
  have hhi := mul_le_mul_of_nonneg_left hz.2 hR.le
  have h1 := dist_triangle_left (y + R • z) y x
  have h2 := dist_triangle x (y + R • z) y
  rw [hu] at h1 h2
  rw [norm_smul,Real.norm_of_nonneg hR.le] at hh h1 h2
  constructor
  · rw [show 7/(8*J)*R = 7/8*(R*(1/J)) by ring]
    linarith
  linarith

omit [IsProbabilityMeasure μ] [MeasurableSpace Ω] in
theorem mesh_local (hM : 1 ≤ M) (hJ : 1 ≤ J) (hR : 0 < R)
    {s : Finset (Space d × Space d)} (hz : ∀ i ∈ s, i.2 ∈ shell d J)
    (hloc : ∀ i ∈ s, ∀ t > 0, ∀ x, MeasurableSet[restrictionSigma H (closedBall x (M*t))]
      {ω | a < X i.1 t x ω}) :
    MeasurableSet[restrictionSigma H (ring y (7/(8*J)) (9*J/8) R)]
      (meshFailure X (1/(8*M)) a s y R) := by
  have hm := zero_lt_one.trans_le hM
  have hj := zero_lt_one.trans_le hJ
  apply MeasurableSet.biUnion (Finset.countable_toSet s)
  intro i hi
  have hzi := hz i hi
  apply (restrictionSigma_mono H (shell_region (y := y) hM hJ hR hzi)) _
  refine hloc i hi _ ?_ _
  rw [norm_smul,Real.norm_of_nonneg hR.le]
  exact mul_pos (by positivity) (mul_pos hR ((div_pos one_pos hj).trans_le hzi.1))

omit [IsProbabilityMeasure μ] in
theorem mesh_indep (hJ : 1 ≤ J)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ) :
    ∀ᶠ R : ℝ in atTop, ∀ y, Indep (restrictionSigma H (closedBall y (9*J/8*R)))
      (restrictionSigma H (ring y (7/(8*J)) (9*J/8) ((2*J^2)*R))) μ := by
  have hj := zero_lt_one.trans_le hJ
  have hgap : 0 < 7/(8*J)*(2*J^2) - 9*J/8 := by
    rw [show 7/(8*J)*(2*J^2) - 9*J/8 = 5*J/8 by field_simp; ring]
    positivity
  filter_upwards [eventually_gt_atTop (ρ/(7/(8*J)*(2*J^2) - 9*J/8))] with R hR y
  have hr := (div_lt_iff₀' hgap).mp hR
  refine hdep _ _ isClosed_closedBall.measurableSet ?_ ⟨_,hr,?_⟩
  · exact ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)).measurableSet
  exact fun x hx z hz => (ring_separation hr x hx z hz).1

end FiniteRange.HJ
