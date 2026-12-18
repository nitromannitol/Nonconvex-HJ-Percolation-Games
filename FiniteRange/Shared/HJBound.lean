import FiniteRange.Shared.IndependentBound
import FiniteRange.HJ.RandomField
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! HJ D0. The independent observations need only use momentum zero, because the
momentum modulus then gives simultaneous bounds on all momentum balls. -/

open MeasureTheory ProbabilityTheory Set
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → Hamiltonian d}

omit [IsProbabilityMeasure μ] in
theorem stationary_eval_tail (hr : ContinuousRandomField H) (hs : Stationary μ H)
    (p z : Space d) (a : ℝ) :
    μ ((fun ω => |H ω p z|) ⁻¹' Ioi a) = μ ((fun ω => |H ω p 0|) ⁻¹' Ioi a) := by
  have hz : Measurable (fun ω q x => H ω q (x + z)) :=
    measurable_pi_iff.mpr fun q => measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (x + z)).comp ((measurable_pi_apply q).comp hr.1)
  have hmeas : Measurable (fun f : Hamiltonian d => |f p 0|) :=
    by
      have mp : Measurable (fun f : Hamiltonian d => f p) := measurable_pi_apply p
      exact continuous_abs.measurable.comp ((measurable_pi_apply (0 : Space d)).comp mp)
  have h := congrArg (fun m : Measure (Hamiltonian d) =>
    m ((fun f => |f p 0|) ⁻¹' Ioi a)) (hs z)
  rw [Measure.map_apply hz (hmeas measurableSet_Ioi),
      Measure.map_apply hr.1 (hmeas measurableSet_Ioi)] at h
  simpa only [preimage_preimage, Function.comp_def, zero_add] using h

omit [IsProbabilityMeasure μ] in
theorem finite_range_eval (hf : FiniteRangeDependence μ H) (hd : 0 < d) (p : Space d) :
    ∃ z : Space d, IndepFun (fun ω => |H ω p 0|) (fun ω => |H ω p z|) μ := by
  obtain ⟨ρ,hρ,hf⟩ := hf
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨z,hz⟩ := exists_norm_eq (Space d) (show 0 ≤ ρ + 1 by linarith)
  have hsep : SeparatedBy ρ {0} {z} := by
    refine ⟨ρ+1, by linarith, ?_⟩
    simp [hz]
  have hi := hf _ _ (measurableSet_singleton _) (measurableSet_singleton _) hsep
  refine ⟨z, indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro s t hs ht
  exact ((indep_iff_forall_indepSet μ).mp hi _ _
    ((continuous_abs.measurable.comp (measurable_restriction_eval H p (mem_singleton (0 : Space d)))) hs)
    ((continuous_abs.measurable.comp (measurable_restriction_eval H p (mem_singleton z))) ht)).measure_inter_eq_mul

theorem bound_at_zero_momentum (hr : ContinuousRandomField H) (hs : Stationary μ H)
    (hf : FiniteRangeDependence μ H) (hd : 0 < d)
    (hx : ∀ z, ∃ c : ℝ, ∀ ω, |H ω 0 0 - H ω 0 z| ≤ c) :
    ∃ A : ℝ, ∀ᵐ ω ∂μ, ∀ z, |H ω 0 z| ≤ A := by
  obtain ⟨z,hz⟩ := finite_range_eval hf hd 0
  obtain ⟨c,hc⟩ := hx z
  refine Shared.stationary_bound (fun z ω => |H ω 0 z|) (x := 0) (y := z)
    hz (c := c) ?_ (stationary_eval_tail hr hs 0) ?_
  · intro ω
    linarith [abs_sub_abs_le_abs_sub (H ω 0 0) (H ω 0 z), hc ω]
  · intro ω
    exact ((hr.2 ω).comp (continuous_const.prodMk continuous_id)).abs

/-- D0, including the common event for every real P ≥ 1. -/
theorem deterministic_bounds (hr : ContinuousRandomField H) (hs : Stationary μ H)
    (hf : FiniteRangeDependence μ H) (hd : 0 < d) (h : UniformRegularity H) :
    ∃ A : ℝ → ℝ, ∀ᵐ ω ∂μ, ∀ P ≥ (1 : ℝ), ∀ p x, ‖p‖ ≤ P → |H ω p x| ≤ A P := by
  obtain ⟨_,_,θ,_,hx⟩ := h 1 le_rfl
  obtain ⟨A,hA⟩ := bound_at_zero_momentum hr hs hf hd
    (fun z => ⟨θ ‖0-z‖, fun ω => hx ω 0 z 0 (by simp)⟩)
  choose C hC hreg using h
  refine ⟨fun P => if hp : 1 ≤ P then A + C P hp * P else A, hA.mono ?_⟩
  intro ω hω P hP p x hp
  simp only [dif_pos (show 1 ≤ P from hP)]
  obtain ⟨_,hl,_⟩ := hreg P hP
  have hl' := hl ω x p 0 hp (by simpa using (zero_le_one.trans hP))
  rw [sub_zero] at hl'
  linarith [abs_sub_abs_le_abs_sub (H ω p x) (H ω 0 x), hω x,
    mul_le_mul_of_nonneg_left hp (hC P hP)]

/-- The same D0 event construction works under G10's weaker momentum regularity. -/
theorem deterministic_bounds_modulus (hr : ContinuousRandomField H) (hs : Stationary μ H)
    (hf : FiniteRangeDependence μ H) (hd : 0 < d) (h : UniformMomentumModulus H) :
    ∃ A : ℝ → ℝ, ∀ᵐ ω ∂μ, ∀ P ≥ (1 : ℝ), ∀ p x, ‖p‖ ≤ P → |H ω p x| ≤ A P := by
  obtain ⟨_,θ,_,hx⟩ := h 1 le_rfl
  obtain ⟨A,hA⟩ := bound_at_zero_momentum hr hs hf hd
    (fun z => ⟨θ ‖0-z‖, fun ω => hx ω 0 z 0 (by simp)⟩)
  choose m n hl hx using h
  refine ⟨fun P => if hp : 1 ≤ P then A + m P hp P else A, hA.mono ?_⟩
  intro ω hω P hP p x hp
  simp only [dif_pos (show 1 ≤ P from hP)]
  have hl' := hl P hP ω x p 0 hp (by simpa using (zero_le_one.trans hP))
  rw [sub_zero] at hl'
  have hm := (m P hP).mono (norm_nonneg p) (zero_le_one.trans hP) hp
  linarith [abs_sub_abs_le_abs_sub (H ω p x) (H ω 0 x), hω x]

end FiniteRange.HJ
