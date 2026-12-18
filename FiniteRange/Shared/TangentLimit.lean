import FiniteRange.Shared.RayInitial
import FiniteRange.Shared.ContactData

/-! The tangent-ball part of HJ A10. No growth assumption is used here,
so the same argument works for the reflected field. -/
open Set Metric Filter MeasureTheory ProbabilityTheory Topology
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d l : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

theorem tangent_limit (h : AffineLaw μ (affineField S)) (hl : l ≠ 0)
    (hH : Measurable H) (hdep : FiniteRangeDependence μ H)
    (hb : ∀ p a, ∃ C M, ContactData μ S H p a C M) :
    TangentConvergence μ (affineField S) hl := by
  intro p ht
  let U := levelU μ hl (affineField S)
  let a := U p
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  obtain ⟨r,e,hr,hr',he,hball⟩ := ht
  by_contra hfail
  obtain ⟨g,π₀,hg,hπ,hfreq⟩ := frequent_low (vanishing_good_le_rapid (logPower_tendsto hl))
    (h.bounded_origin R p) hfail
  have hπ' : π₀ ≤ 1 := by obtain ⟨t,ht⟩ := hfreq.exists; exact ht.le.trans measureReal_le_one
  obtain ⟨ρ,_,hρ⟩ := hdep
  obtain ⟨C,M,hdata⟩ := hb p a
  have hdet := hdata.bounds (a-1/2) ⟨by linarith,by linarith⟩
  have hM := zero_lt_one.trans_le hdet.speed
  let P := witnessCap p C
  have hP : 1 ≤ P := by unfold P witnessCap; linarith [hdet.constant,norm_nonneg p]
  have hp : ‖p‖ ≤ P := by unfold P witnessCap; linarith [hdet.constant]
  obtain ⟨L,_,hL,_,hsp,_⟩ := h.moduli P hP
  obtain ⟨m,hm,hm'⟩ := ray_mesh hL hg
  let ε := 1/(8*coverBase d^2)
  have hB := zero_lt_one.trans (coverBase_gt d)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN,hcnt⟩ := ray_count d hM hm hπ hπ' hε
  obtain ⟨δ,hδ,hδ',hderr,hround⟩ := ray_delta N M r hg hm'
  let q := p+(r*δ)•e
  let Q := closedBall (p+r•e) (r-r*δ)
  have hu := mul_pos hr hδ
  have hrad : 0 < r-r*δ := by nlinarith
  have hq : ‖q-p‖ ≤ r*δ := by
    unfold q
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hu.le,he,mul_one]
  have hqQ : q ∈ Q := by
    unfold Q
    rw [mem_closedBall,dist_eq_norm]
    unfold q
    rw [add_sub_add_left_eq_sub,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_neg (by linarith : r*δ-r < 0),he,mul_one]
    linarith
  have hQ (ξ : Space d) (hξ : ‖ξ-(p+r•e)‖ ≤ r-r*δ) : ‖ξ‖ ≤ P := by
    have hh := norm_add_le p (r•e)
    rw [norm_smul,Real.norm_of_nonneg hr.le,he,mul_one] at hh
    unfold P witnessCap
    linarith [norm_le_norm_sub_add ξ (p+r•e),hdet.constant]
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn
    (show Q.Nonempty from ⟨q,hqQ⟩) (h.levels hl).1.continuousOn
  have hx' : U x < a := hball _ (closedBall_subset_ball (by linarith : r-r*δ < r) hx)
  obtain ⟨c,hc,hca⟩ := exists_between (max_lt hx'
    (max_lt (by linarith : a-1 < a) (by linarith : a-g/4 < a)))
  obtain ⟨hxc,hc'⟩ := max_lt_iff.mp hc
  obtain ⟨hca',hcg⟩ := max_lt_iff.mp hc'
  obtain ⟨β,hβ,hβ'⟩ := exists_between (sub_pos.mpr hxc)
  obtain ⟨τ,hτ,hτδ,hgap⟩ := ray_tau hM hr hδ hβ
  have hsub (ξ) (hξ : ξ ∈ Q) : U ξ < c-β :=
    (show U ξ ≤ U x from hmax hξ).trans_lt (by linarith)
  have hspace (T : ℝ) (hT : 0 < T) (ω : Ω) (x z : Space d) :
      |affineDecrease (S ω) T x p-affineDecrease (S ω) T z p| ≤ L*‖x-z‖/T := by
    have hh := hsp p hp T hT T ⟨le_rfl,by linarith⟩ x z ω
    rw [add_sub_cancel_right,dist_eq_norm] at hh
    exact hh
  have hi := ray_initial h hl hH hdata.localPlane hρ hN hM hr hδ hδ' hτ hτδ hβ hm hL
    he hp hQ hgap hcg hderr hround hspace hsub hg hπ' hε hcnt hfreq
  have hqP := hQ q (by rwa [← dist_eq_norm,← mem_closedBall])
  have hcs (i) : 0 < contactSlope (r*δ) i := by unfold contactSlope; positivity
  apply hca.not_ge
  refine contact_threshold hl h (hdata.bounds c ⟨hca',hca⟩) hu hq hqP
    (lt_of_lt_of_le (hsub q hqQ) (sub_le_self _ hβ.le)) hρ
    (fun s hs i => hdata.localContact _ (mul_pos hM hs) _ (hcs i) c q)
    (fun s hs i => hdata.statContact _ (mul_pos hM hs) _ (hcs i) c q)
    (fun s hs x => hdata.statSlope s hs c q x hqP) ?_
  refine hi.mono fun s hs => (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ 2*coverBase d^2)).trans ?_
  unfold ε
  field_simp
  <;> norm_num

end FiniteRange.HJ
