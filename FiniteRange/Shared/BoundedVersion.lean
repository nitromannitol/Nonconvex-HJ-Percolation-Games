import FiniteRange.Shared.HJBound

/-! D0. Make uniform bounds hold in every sample. The replacement is equal
to the original *whole* field almost surely. Independence therefore transfers
for the two entire restrictions, including all momenta simultaneously. -/
open Set MeasureTheory ProbabilityTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H G : Ω → Hamiltonian d}

def sampledRestriction (H : Ω → Hamiltonian d) (E : Set (Space d)) (ω : Ω) :
    Space d → E → ℝ := fun p x => H ω p x

omit [MeasurableSpace Ω] in
theorem restriction_comap (H : Ω → Hamiltonian d) (E : Set (Space d)) :
    restrictionSigma H E = MeasurableSpace.comap (sampledRestriction H E) inferInstance := by
  apply le_antisymm
  · apply iSup_le
    intro p
    apply iSup_le
    intro x
    rw [← measurable_iff_comap_le]
    exact (measurable_pi_apply x).comp ((measurable_pi_apply p).comp
      (show Measurable[MeasurableSpace.comap (sampledRestriction H E) inferInstance]
        (sampledRestriction H E) from measurable_iff_comap_le.mpr le_rfl))
  rw [← measurable_iff_comap_le]
  letI := restrictionSigma H E
  exact measurable_pi_iff.mpr fun p => measurable_pi_iff.mpr fun x =>
    measurable_restriction_eval H p x.property

theorem finiteRange_congr (h : FiniteRangeDependence μ H) (he : H =ᵐ[μ] G) :
    FiniteRangeDependence μ G := by
  obtain ⟨ρ,hρ,hd⟩ := h
  refine ⟨ρ,hρ,?_⟩
  intro E F hm hn hs
  have hh := hd E F hm hn hs
  rw [restriction_comap,restriction_comap] at hh ⊢
  have hi : IndepFun (sampledRestriction H E) (sampledRestriction H F) μ := hh
  have he' (K : Set (Space d)) : sampledRestriction H K =ᵐ[μ] sampledRestriction G K := by
    filter_upwards [he] with ω hω
    unfold sampledRestriction
    rw [hω]
  exact hi.congr (he' E) (he' F)

theorem stationary_congr (h : Stationary μ H) (he : H =ᵐ[μ] G) :
    Stationary μ G := by
  intro z
  have hh : (fun ω p x => H ω p (x+z)) =ᵐ[μ] (fun ω p x => G ω p (x+z)) := by
    filter_upwards [he] with ω hω
    rw [hω]
  rw [← Measure.map_congr hh,← Measure.map_congr he,h z]

theorem bounded_version [IsProbabilityMeasure μ] (hd : 0 < d) (h : StandingHypotheses μ H) :
    ∃ G : Ω → Hamiltonian d, H =ᵐ[μ] G ∧ StandingHypotheses μ G ∧
      ∀ P ≥ (1:ℝ), ∃ A : ℝ, 0 ≤ A ∧ MomentumBound G P A := by
  classical
  obtain ⟨A,hA⟩ := deterministic_bounds h.randomField h.stationary h.finiteRange hd h.regularity
  obtain ⟨ω₀,h₀⟩ := hA.exists
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hA)
  let f := fun ω => if ω ∈ N then ω₀ else ω
  have hf : Measurable f := measurable_const.ite hm measurable_id
  have he : H =ᵐ[μ] (fun ω => H (f ω)) := by
    filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ N by simpa [ae_iff] using hn] with ω hω
    simp only [f,if_neg hω]
  refine ⟨fun ω => H (f ω),he,⟨⟨h.randomField.1.comp hf,fun ω => h.randomField.2 (f ω)⟩,
    ?_,?_,stationary_congr h.stationary he,finiteRange_congr h.finiteRange he⟩,?_⟩
  · intro P hP
    obtain ⟨C,hC,θ,hc,hm⟩ := h.regularity P hP
    exact ⟨C,hC,θ,fun ω => hc (f ω),fun ω => hm (f ω)⟩
  · intro a
    obtain ⟨R,hR,hr⟩ := h.coercivity a
    exact ⟨R,hR,fun ω => hr (f ω)⟩
  intro P hP
  refine ⟨max 0 (A P),le_max_left _ _,?_⟩
  intro ω p x hp
  apply le_trans _ (le_max_right _ _)
  change |H (if ω ∈ N then ω₀ else ω) p x| ≤ A P
  split
  · exact h₀ P hP p x hp
  next hω => exact (not_not.mp (mt (@hN ω) hω)) P hP p x hp

end FiniteRange.HJ
