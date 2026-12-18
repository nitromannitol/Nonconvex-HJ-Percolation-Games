import FiniteRange.Shared.EvolutionBounds

/-! Reflection of the affine law exchanges the two strict-tail thresholds.
In particular lower active convergence uses no growth condition on the
reflected field. -/
open MeasureTheory Filter Set Topology
namespace FiniteRange.Shared
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω}
local notation "V" => EuclideanSpace ℝ (Fin d)

def reversedField (X : Observation d Ω) : Observation d Ω := fun p t x ω => -X (-p) t x ω

omit [IsProbabilityMeasure μ] in
theorem AffineLaw.reversed (h : AffineLaw μ X) : AffineLaw μ (reversedField X) := by
  have hh := h.flip
  refine ⟨fun p => hh.bounded (-p),fun p => hh.stationary (-p),?_⟩
  intro P hP
  obtain ⟨C,M,hC,hM,ht,hs⟩ := hh.moduli P hP
  refine ⟨C,M,hC,hM,fun p hp => ht (-p) (by simpa using hp),?_⟩
  intro t ht x ω p q hp hq
  simpa only [FiniteRange.Shared.flip,reversedField,dist_neg_neg] using!
    hs t ht x ω (-p) (-q) (by simpa using hp) (by simpa using hq)

theorem reversed_levels (h : AffineLaw μ X) (hk : k ≠ 0) :
    levelU μ hk (reversedField X) = reflect (levelV μ hk X) ∧
    levelV μ hk (reversedField X) = reflect (levelU μ hk X) := by
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hk
  exact ⟨funext fun p => upper_neg (h.bounded_origin R (-p)),
    funext fun p => lower_neg (h.bounded_origin R (-p))⟩

theorem active_reflect {f : V → ℝ} {p : V} (hp : Active f p) :
    Active (reflect f) (-p) := by
  intro h
  have he := (continuous_neg.tendsto p).eventually h
  exact hp (he.mono fun q hq => by simpa [reflect] using hq)

def TangentConvergence (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Observation d Ω)
    (hk : k ≠ 0) : Prop :=
  ∀ p, Tangent (levelU μ hk X) p →
    Tendsto (origin X p) ((vanishing atTop).good μ) (𝓝 (levelU μ hk X p))

theorem active_upper (h : AffineLaw μ X) (hk : k ≠ 0) (ht : TangentConvergence μ X hk) :
    ∀ p, Active (levelU μ hk X) p →
      Tendsto (origin X p) ((vanishing atTop).good μ) (𝓝 (levelU μ hk X p)) :=
  active_convergence (h.slopes (vanishing atTop)) (h.levels hk).1 ht

theorem active_lower (h : AffineLaw μ X) (hk : k ≠ 0)
    (ht : TangentConvergence μ (reversedField X) hk) :
    ∀ p, Active (levelV μ hk X) p →
      Tendsto (origin X p) ((vanishing atTop).good μ) (𝓝 (levelV μ hk X p)) := by
  intro p hp
  have he := active_upper h.reversed hk ht (-p)
    (by rw [(reversed_levels h hk).1]; exact active_reflect hp)
  rw [(reversed_levels h hk).1] at he
  simpa only [reflect,neg_neg,origin,reversedField] using! he.neg

end
end FiniteRange.Shared
