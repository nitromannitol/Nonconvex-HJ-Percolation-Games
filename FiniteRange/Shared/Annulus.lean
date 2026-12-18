import FiniteRange.Shared.RingLocal
import FiniteRange.Shared.Grid

/-! HJ G4. Independent trials for a single center and a simultaneous choice
for all centers using a unit cover. -/
open Filter Set MeasureTheory ProbabilityTheory Real Metric
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω} {H : Ω → Hamiltonian d} {J M ρ a : ℝ}

noncomputable def ringWindow (T : ℝ) :=
  Icc (T ^ ((1:ℝ)/2)) (T ^ ((1:ℝ)/2) * exp (1/4*log T))

theorem ringWindow_eq {T : ℝ} (hT : 0 < T) :
    ringWindow T = Icc (T ^ ((1:ℝ)/2)) (T ^ ((3:ℝ)/4)) := by
  unfold ringWindow
  rw [show (3:ℝ)/4 = 1/2+1/4 by norm_num,rpow_add hT, mul_comm (1/4 : ℝ),
    ← rpow_def_of_pos hT]

theorem window_error {f : ℝ → ℝ} (hf : LogTail k f) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ T : ℝ in atTop, ∀ R ∈ ringWindow T, f R ≤ exp (-B * log T^k) := by
  obtain ⟨t₀,ht₀⟩ := eventually_atTop.mp (hf (B*2^k) (by positivity))
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop
    (show (0:ℝ) < 1/2 by norm_num)).eventually (eventually_ge_atTop t₀)] with T ht ht' R hR
  have ht0 := zero_lt_one.trans ht
  apply (ht₀ _ (ht'.trans hR.1)).trans
  have hlo := log_le_log (rpow_pos_of_pos ht0 _) hR.1
  rw [log_rpow ht0] at hlo
  have hp := pow_le_pow_left₀ (log_nonneg ht.le)
    (show log T ≤ 2*log R by linarith) k
  rw [mul_pow] at hp
  exact exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hp hB.le])

theorem center_trials (hM : 1 ≤ M) (hJ : 1 ≤ J)
    {s : Finset (Space d × Space d)} (hz : ∀ i ∈ s, i.2 ∈ shell d J)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hloc : ∀ i ∈ s, ∀ t > 0, ∀ x, MeasurableSet[restrictionSigma H (closedBall x (M*t))]
      {ω | a < X i.1 t x ω})
    {f : ℝ → ℝ} (hf : LogTail k f)
    (h : ∀ R > 0, ∀ y, μ.real (meshFailure X (1/(8*M)) a s y R) ≤ f R) :
    ∀ A : ℝ, 0 < A → ∀ᶠ T : ℝ in atTop, ∀ y : Space d,
      μ.real {ω | ∀ R ∈ ringWindow T, ω ∈ meshFailure X (1/(8*M)) a s y R} ≤
        exp (-A * log T^(k+1)) := by
  have hD : 1 < 2*J^2 := by nlinarith
  have hj := zero_lt_one.trans_le hJ
  have hr : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have ht : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  suffices hz' : ∀ A : ℝ, 0 < A → ∀ᶠ T : ℝ in atTop, ∀ y ∈ (univ : Set (Space d)),
      μ.real {ω | ∀ R ∈ ringWindow T, ω ∈ meshFailure X (1/(8*M)) a s y R} ≤
        exp (-A * log T^(k+1)) by
    simpa using hz'
  apply amplify_log (restrictionSigma H) (fun _ _ h => restrictionSigma_mono H h)
    (a := 7/(8*J)) hD (show 0 ≤ 9*J/8 by positivity)
    (show (0:ℝ) < 1/4 by norm_num) ht (fun t => t ^ ((1:ℝ)/2)) (fun _ => univ)
    (fun _ => meshFailure X (1/(8*M)) a s)
  · obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp (mesh_indep hJ hdep)
    filter_upwards [hr.eventually (eventually_ge_atTop R₀),hr.eventually
      (eventually_gt_atTop 0)] with T ht' ht0
    exact ⟨ht0,fun y _ R hR => hR₀ R (ht'.trans hR) y⟩
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with T hT y _ R hR
    exact mesh_local hM hJ (hT.trans_le hR.1) hz hloc
  intro B hB
  filter_upwards [window_error hf B hB,hr.eventually (eventually_gt_atTop 0)]
    with T ht' hT y _ R hR
  exact (h R (hT.trans_le hR.1) y).trans (ht' R hR)

end FiniteRange.HJ
