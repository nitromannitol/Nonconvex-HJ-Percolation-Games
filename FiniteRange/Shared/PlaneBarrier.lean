import FiniteRange.Shared.LocalEstimates
import FiniteRange.HJ.CauchyComparison

/-! Sharp one-sided bounds for arbitrary planes. Only regularity and
strip continuity of the Cauchy solution enter the comparison. -/
open Set Metric MeasureTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

theorem UniformRegularity.modulus (h : UniformRegularity H) : UniformMomentumModulus H := by
  intro P hp
  obtain ⟨C,hC,θ,hp',hx⟩ := h P hp
  exact ⟨⟨fun r => C*r,fun _ hr => mul_nonneg hC hr,fun _ _ _ _ hle =>
    mul_le_mul_of_nonneg_left hle hC,mul_zero _,(continuous_const.mul continuous_id).continuousAt⟩,
    θ,hp',hx⟩

theorem plane_upper (h : UniformMomentumModulus H) (hs : ∀ ω, SolvesCauchy (H ω) (S ω))
    (p : Space d) (a : ℝ) (ha : ∀ ω x, a ≤ H ω p x)
    (t : ℝ) (ht : 0 < t) (ω : Ω) (x : Space d) :
    S ω t (plane p) x ≤ plane p x - t*a := by
  let T := t+1
  have hT : 0 < T := by unfold T; linarith
  let w := fun z : SpaceTime d => plane p z.1 - z.2*a
  let u := fun z : SpaceTime d => S ω z.2 (plane p) z.1
  have hp := norm_nonneg p
  obtain ⟨θp,θx,hp',hx⟩ := h (‖p‖+1) (by linarith)
  obtain ⟨hHx,hHp⟩ := modulus_comparison_hypotheses θp θx (hp' ω) (hx ω)
  have hplane := plane_lipschitz (p := p) le_rfl
  have hu := hs ω _ (spatialLipschitz_uniformContinuous hp hplane)
  have hdom : openStrip d T ⊆ positiveTime d := fun z hz => ⟨mem_univ _,hz.2.1⟩
  have hsub := subsolution_restrict_open hu.1.2.1 (isOpen_openStrip d T) hdom
  have hsup := affine_upper_supersolution (H := H ω) (isOpen_openStrip d T) p a
    (fun z _ => ha ω z.1)
  have hw : Continuous w :=
    ((spatialLipschitz_uniformContinuous hp hplane).continuous.comp continuous_fst).sub
      (continuous_snd.mul continuous_const)
  have huu := hu.2.2 T hT.le
  obtain ⟨C,_,hC⟩ := uniform_strip_deviation hT.le huu
  have hb : ∀ z ∈ closedStrip d T, u z - w z ≤ C + T*|a| := by
    intro z hz
    have hh := (abs_le.mp (hC z.1 z.2 hz.2.1 hz.2.2)).2
    rw [show S ω (z.1, (0:ℝ)).2 (plane p) (z.1,(0:ℝ)).1 = plane p z.1 from hu.2.1 _] at hh
    change u z - plane p z.1 ≤ C at hh
    unfold w
    linarith [mul_le_mul_of_nonneg_left (le_abs_self a) hz.2.1,
      mul_le_mul_of_nonneg_right hz.2.2 (abs_nonneg a)]
  have ht' : t < T := by unfold T; linarith
  refine strip_comparison_lipschitz_super hp hHx hHp hT huu.continuousOn.upperSemicontinuousOn
    hw.continuousOn.lowerSemicontinuousOn hsub hsup ?_ ?_ hb (x,t) ⟨mem_univ _,ht.le,ht'.le⟩ ht'
  · intro z _
    exact spatialLipschitz_add_const hplane (-(z.2*a))
  intro y
  change S ω 0 (plane p) y ≤ plane p y - 0*a
  simpa using (hu.2.1 y).le

theorem affine_from_evolution [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X3 : ConeComparisonX3 d) (hd : 2 ≤ d) (hf : StandingHypotheses μ H)
    (h : EvolutionData H S) :
    AffineConclusion μ S (levelU μ one_ne_zero (affineField S)) :=
  h.affine X3 hd hf fun p a ha t ht ω =>
    plane_upper hf.regularity.modulus h.solves p a ha t ht ω 0

end FiniteRange.HJ
