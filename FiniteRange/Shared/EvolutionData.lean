import FiniteRange.Shared.ContactData
import FiniteRange.HJ.AffineRestriction
import FiniteRange.HJ.Symmetries

/-! HJ D3 and G0. Consequences of uniform Cauchy estimates in either sign.
The reflection preserves the spatial restriction sigma fields. -/
open Set Metric MeasureTheory ProbabilityTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

structure EvolutionData (H : Ω → Hamiltonian d) (S : Ω → Evolution d) : Prop where
  solves : ∀ ω, SolvesCauchy (H ω) (S ω)
  add : ∀ ω, AddsConstants (S ω)
  semi : ∀ ω, IsEvolutionSemigroup (S ω)
  estimates : ∀ P ≥ (1:ℝ), ∃ A L : ℝ, 0 ≤ A ∧ 0 ≤ L ∧
    ∀ ω g, SpatialLipschitz P g →
      (∀ t ≥ 0, SpatialLipschitz L (S ω t g)) ∧
      ∀ x s t, 0 ≤ s → 0 ≤ t → |S ω s g x-S ω t g x| ≤ A*|s-t|

omit [MeasurableSpace Ω] in
theorem reflect_regular (h : UniformRegularity H) :
    UniformRegularity (fun ω => reflectedHamiltonian (H ω)) := by
  intro P hp
  obtain ⟨C,hC,θ,hl,hm⟩ := h P hp
  refine ⟨C,hC,θ,fun ω x p q hp hq => ?_,fun ω x y p hp => ?_⟩
  · have hh := hl ω x (-p) (-q) (by simpa using hp) (by simpa using hq)
    rw [neg_sub_neg,norm_sub_rev] at hh
    change |-H ω (-p) x - -H ω (-q) x| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    exact hh
  change |-H ω (-p) x - -H ω (-p) y| ≤ _
  rw [neg_sub_neg,abs_sub_comm]
  exact hm ω x y (-p) (by simpa using hp)

omit [MeasurableSpace Ω] in
theorem reflected_sigma_le (H : Ω → Hamiltonian d) (E : Set (Space d)) :
    restrictionSigma (fun ω => reflectedHamiltonian (H ω)) E ≤ restrictionSigma H E := by
  apply iSup_le
  intro p
  apply iSup_le
  intro x
  rw [← measurable_iff_comap_le]
  exact (measurable_restriction_eval H (-p) x.property).neg

theorem reflected_measurable (d : ℕ) :
    Measurable (reflectedHamiltonian (d := d)) := by
  exact measurable_pi_iff.mpr fun p => measurable_pi_iff.mpr fun x =>
    (show Measurable (fun F : Hamiltonian d => F (-p) x) from
      (measurable_pi_apply x).comp (measurable_pi_apply (-p))).neg

theorem reflect_random (h : ContinuousRandomField H) :
    ContinuousRandomField (fun ω => reflectedHamiltonian (H ω)) := by
  refine ⟨(reflected_measurable d).comp h.1,fun ω => ?_⟩
  exact ((h.2 ω).comp (continuous_fst.neg.prodMk continuous_snd)).neg

theorem reflect_stationary (h : ContinuousRandomField H) (hs : Stationary μ H) :
    Stationary μ (fun ω => reflectedHamiltonian (H ω)) := by
  intro z
  have hm : Measurable (fun ω p x => H ω p (x+z)) :=
    measurable_pi_iff.mpr fun p => measurable_pi_iff.mpr fun x =>
      (measurable_pi_apply (x+z)).comp ((measurable_pi_apply p).comp h.1)
  have hh := congrArg (Measure.map (reflectedHamiltonian (d := d))) (hs z)
  rw [Measure.map_map (reflected_measurable d) hm,Measure.map_map (reflected_measurable d) h.1] at hh
  exact hh

omit [MeasurableSpace Ω] in
theorem EvolutionData.reflected (h : EvolutionData H S) :
    EvolutionData (fun ω => reflectedHamiltonian (H ω)) (fun ω => reflectedEvolution (S ω)) := by
  refine ⟨fun ω => reflectedEvolution_solves (h.solves ω),?_,?_,?_⟩
  · intro ω t ht g hg c
    funext x
    have heq : (fun y => -(g y+c)) = fun y => -g y + -c := by funext y; ring
    unfold reflectedEvolution
    rw [heq,h.add ω t ht _ hg.neg]
    ring
  · intro ω
    constructor
    · intro g hg
      funext x
      rw [reflectedEvolution,(h.semi ω).1 _ hg.neg,neg_neg]
    intro s t hs ht g hg
    funext x
    simp only [reflectedEvolution,neg_neg,(h.semi ω).2 s t hs ht _ hg.neg]
  intro P hP
  obtain ⟨A,L,hA,hL,he⟩ := h.estimates P hP
  refine ⟨A,L,hA,hL,?_⟩
  intro ω g hg
  have hn : SpatialLipschitz P (fun y => -g y) := by
    intro x y
    rw [neg_sub_neg,abs_sub_comm]
    exact hg x y
  obtain ⟨hs,ht⟩ := he ω _ hn
  constructor
  · intro t hpos x y
    rw [reflectedEvolution,reflectedEvolution,neg_sub_neg,abs_sub_comm]
    exact hs t hpos x y
  intro x s t hs' ht'
  rw [reflectedEvolution,reflectedEvolution,neg_sub_neg,abs_sub_comm]
  exact ht x s t hs' ht'

end FiniteRange.HJ
