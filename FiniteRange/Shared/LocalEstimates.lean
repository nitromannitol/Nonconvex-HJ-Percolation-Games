import FiniteRange.Shared.BallEstimates
import FiniteRange.Shared.AffineTheorem

/-! Derive the local and stationary observations used in the entire affine
proof directly from the Cauchy estimates, uniform regularity, and X3. -/
open Set Metric MeasureTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

theorem EvolutionData.contact (h : EvolutionData H S) (X3 : ConeComparisonX3 d)
    (hH : ContinuousRandomField H) (hr : UniformRegularity H) (hst : Stationary μ H)
    (p : Space d) (a : ℝ) : ∃ C M, ContactData μ S H p a C M := by
  obtain ⟨A,L,hA,hL,he⟩ := h.estimates (max 1 ‖p‖) (le_max_left _ _)
  let C := max (‖p‖+L) (A+|a|+1)
  have hC : 1 ≤ C := le_max_of_le_right (by linarith [abs_nonneg a])
  let P := witnessCap p C
  have hP : 1 ≤ P := by unfold P witnessCap; linarith [norm_nonneg p]
  obtain ⟨A',L',M,hm⟩ := h.ball hr hP
  have hM := zero_lt_one.trans_le hm.speed
  have hP' := zero_le_one.trans hP
  have hPL := add_nonneg hP' hm.space
  obtain ⟨θ,hmod⟩ := hm.spatial
  refine ⟨C,M,?_,hm.planeLocal X3 hH h,?_,?_,?_⟩
  · intro c hc
    have hca : |c| ≤ |a|+1 := abs_le.mpr
      ⟨by linarith [hc.1,neg_le_abs a],by linarith [hc.2,le_abs_self a]⟩
    refine ⟨hm.speed,hC,h.semi,h.add,hm.order X3 hH h,L,A,hL,hA,le_max_left _ _,
      le_max_of_le_right (by linarith),?_,?_⟩
    · exact fun ω => (he ω _ (plane_lipschitz (le_max_right 1 ‖p‖))).1
    exact fun ω => (he ω _ (plane_lipschitz (le_max_right 1 ‖p‖))).2
  · intro R hR v _ c q x
    simpa only [contactEvent,dist_eq_norm] using
      measurable_affineContact_restriction (v := v) (c := c) X3 hH S hP' hm.space
        (le_max_right _ _) hM hR.le hPL hm.lip θ hmod h.solves hm.planes hm.variation x q
  · intro R hR v _ c q hq x
    exact (affine_compact_events_stationary (v := v) (c := c) X3 hH hst S hP' hm.space
      (le_max_right _ _) hM hR.le hPL hm.lip θ hmod h.solves h.add hm.planes hm.variation
      x q hq (div_pos hR hM) (mul_div_cancel₀ R hM.ne').symm).1
  intro s hs c q x hq
  exact (affine_compact_events_stationary (v := 1) (c := c) X3 hH hst S hP' hm.space
    (le_max_right _ _) hM (mul_pos hM hs).le hPL hm.lip θ hmod h.solves h.add hm.planes
    hm.variation x q hq hs rfl).2

theorem EvolutionData.law [IsProbabilityMeasure μ] (h : EvolutionData H S)
    (X3 : ConeComparisonX3 d) (hH : ContinuousRandomField H) (hr : UniformRegularity H)
    (hst : Stationary μ H) : AffineLaw μ (affineField S) := by
  apply affineLaw_of_evolution h.add
  · intro p
    obtain ⟨_,_,_,hb⟩ := h.ball hr (le_max_left 1 ‖p‖)
    exact hb.stationarity X3 hH hst h p (le_max_right _ _)
  intro P hP
  obtain ⟨A,L,M,hb⟩ := h.ball hr hP
  refine ⟨A,L,M,hb.time,hb.space,zero_le_one.trans hb.speed,hb.order X3 hH h,?_⟩
  intro ω p hp t ht
  refine ⟨hb.planes ω p hp t ht.le,?_⟩
  intro x
  have htime := hb.tm ω _ (plane_lipschitz hp) x
  constructor
  · have hh := htime 0 t le_rfl ht.le
    rw [(h.semi ω).1 _ (spatialLipschitz_uniformContinuous (norm_nonneg p)
      (plane_lipschitz le_rfl)),zero_sub,abs_neg,abs_of_pos ht] at hh
    exact hh
  intro u hu
  simpa only [abs_of_nonneg (sub_nonneg.mpr hu)] using htime u t (ht.le.trans hu) ht.le

theorem EvolutionData.affine [IsProbabilityMeasure μ] (h : EvolutionData H S)
    (X3 : ConeComparisonX3 d) (hd : 2 ≤ d) (hf : StandingHypotheses μ H)
    (hbar : ∀ p a, (∀ ω x, a ≤ H ω p x) → ∀ t > 0, ∀ ω,
      S ω t (plane p) 0 ≤ plane p 0 - t*a) :
    AffineConclusion μ S (levelU μ one_ne_zero (affineField S)) := by
  have hH := hf.randomField
  apply affine_conclusion hd (h.law X3 hH hf.regularity hf.stationary) hH.1 hf.finiteRange
    hf.coercivity hbar (h.contact X3 hH hf.regularity hf.stationary)
  intro p a
  obtain ⟨C,M,hr⟩ := h.reflected.contact X3 (reflect_random hH) (reflect_regular hf.regularity)
    (reflect_stationary hH hf.stationary) p a
  refine ⟨C,M,hr.bounds,?_,?_,hr.statContact,hr.statSlope⟩
  · intro q hq t ht x u
    exact reflected_sigma_le H _ _ (hr.localPlane q hq t ht x u)
  intro R hR v hv c q x
  exact reflected_sigma_le H _ _ (hr.localContact R hR v hv c q x)

end FiniteRange.HJ
