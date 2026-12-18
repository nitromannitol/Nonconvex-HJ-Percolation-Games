import FiniteRange.Shared.BoundedVersion

/-! G10. Uniform versions under the momentum-modulus assumption. -/
open MeasureTheory ProbabilityTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {H : Ω → Hamiltonian d}

structure ModulusHypotheses (μ : Measure Ω) (H : Ω → Hamiltonian d) : Prop where
  randomField : ContinuousRandomField H
  regularity : UniformMomentumModulus H
  coercivity : UniformCoercivity H
  stationary : Stationary μ H
  finiteRange : FiniteRangeDependence μ H

theorem bounded_version_modulus [IsProbabilityMeasure μ] (hd : 0 < d) (h : ModulusHypotheses μ H) :
    ∃ G : Ω → Hamiltonian d, H =ᵐ[μ] G ∧ ModulusHypotheses μ G ∧
      ∀ P ≥ (1:ℝ), ∃ A : ℝ, 0 ≤ A ∧ MomentumBound G P A := by
  classical
  obtain ⟨A,hA⟩ := deterministic_bounds_modulus h.randomField h.stationary h.finiteRange hd h.regularity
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
    obtain ⟨C,θ,hc,hm⟩ := h.regularity P hP
    exact ⟨C,θ,fun ω => hc (f ω),fun ω => hm (f ω)⟩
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
