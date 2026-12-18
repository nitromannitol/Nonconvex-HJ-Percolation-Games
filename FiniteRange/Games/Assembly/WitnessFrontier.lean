import FiniteRange.Games.Assembly.BoundaryWitness

/-! H9. Cap the low part of the terminal body, rule out the upper
frontier sign, and translate the resulting separating body. -/
open Set Filter MeasureTheory Metric
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem translated_frontier {K : Set E} {V U : E → ℝ} {p : E} {a b : ℝ}
    (hK : IsCompact K) (hi : (0:E) ∈ interior K)
    (hf : ∀ q ∈ frontier K, V (p+q) < a ∧ b ≤ U (p+q)) :
    IsCompact ((fun q => -p+q) ⁻¹' K) ∧ p ∈ interior ((fun q => -p+q) ⁻¹' K) ∧
      ∀ q ∈ frontier ((fun q => -p+q) ⁻¹' K), V q ≤ a ∧ b ≤ U q := by
  let e := Homeomorph.addLeft (-p)
  refine ⟨e.isCompact_preimage.mpr hK,?_,?_⟩
  · change p ∈ interior (e ⁻¹' K)
    rw [← e.preimage_interior]
    change -p+p ∈ interior K
    rwa [neg_add_cancel]
  change ∀ q ∈ frontier (e ⁻¹' K), V q ≤ a ∧ b ≤ U q
  rw [← e.preimage_frontier]
  intro q hq
  have hh := hf (-p+q) hq
  rw [add_neg_cancel_left] at hh
  exact ⟨hh.1.le,hh.2⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem translate_gap_body {K : Set E} {V U : E → ℝ} {p : E} {a b : ℝ}
    (hK : IsCompact K) (hi : (0:E) ∈ interior K)
    (hf : ∀ q ∈ frontier K, V (p+q) < a ∧ b ≤ U (p+q)) :
    GapBody V U p a b := by
  exact ⟨_,translated_frontier hK hi hf⟩

def ConvexGapBody (V U : E → ℝ) (p : E) (a b : ℝ) : Prop :=
  ∃ K : Set E, Convex ℝ K ∧ IsCompact K ∧ p ∈ interior K ∧
    ∀ q ∈ frontier K, V q ≤ a ∧ b ≤ U q

omit [FiniteDimensional ℝ E] in
theorem ConvexGapBody.gap {V U : E → ℝ} {p : E} {a b : ℝ}
    (h : ConvexGapBody V U p a b) : GapBody V U p a b := by
  obtain ⟨K,_,hK⟩ := h
  exact ⟨K,hK⟩

namespace TranslateModel
variable (m : TranslateModel X I J μ d)

omit [FiniteDimensional ℝ E] in
theorem witness_frontier (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {K : Set E} {V U : E → ℝ} {p : E} {a b c c' C H M δ : ℝ} {radial : Prop}
    (hrank : 1 < Module.rank ℝ E) (hab : a < b) (hbc : b < c)
    (hC : 1 ≤ C) (hM : 0 ≤ M) (hδ : 0 < δ) (hH : 2 ≤ H) (hD : m.D ≤ H)
    (hgap : c' < c-2*(C+1)/H)
    (hV : Continuous V) (Low : Set E) (hLow : ∀ q, V q = a ∨ U q < b → q ∈ Low)
    (hcap : ¬radial → ∀ q ∈ Low, c' ≤ U q → ‖q-p‖ ≤ C)
    (hterm : Disjoint {q : E | ‖q‖ ≤ C ∧ p+q ∈ Low} (frontier K))
    (hK : IsCompact K) (hstrict : StrictConvex ℝ K)
    (hbody : closedBall (0:E) δ ⊆ K) (hi : (0:E) ∈ interior K) (hb : ∀ q ∈ K, ‖q‖ ≤ C+1)
    (hw : ∀ u : ℝ, a < u → ∀ ξ : ℝ, 0 < ξ → ∀ τ : ℝ, 0 < τ →
      Nonempty (m.Witness pos p U V K radial (C+1) δ H c u ξ τ M)) :
    ConvexGapBody V U p a b := by
  have hA : 0 < C+1 := by linarith only [hC]
  have hh := sub_pos.mpr hgap
  obtain ⟨w⟩ := hw b hab _ (half_pos hh) 1 one_pos
  have hsmall := w.cap_low hdist hA.le hδ.le (by linarith only [hH]) hD hb
    (show c'+(c-2*(C+1)/H-c')/2 < c-2*(C+1)/H by linarith only [hgap]) Low
    (by simpa only [add_sub_cancel_right] using hcap)
  rw [add_sub_cancel_right] at hsmall
  refine ⟨_,hstrict.convex.translate_preimage_right (-p),translated_frontier hK hi ?_⟩
  apply boundary_sign_of_low_cap U V p hab hV Low hLow hK hstrict.convex hi hrank hterm hsmall
  intro u k₁ k₂ hu hu' hk hk' hfront
  have hf := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  have hv : Continuous (fun r : E => V (p+r)) := hV.comp (continuous_const.add continuous_id)
  obtain ⟨x,hx,hmin⟩ := hf.exists_isMinOn (frontier_connected hrank hK hstrict.convex hi).nonempty
    hv.continuousOn
  have hξ := sub_pos.mpr (hfront x hx)
  obtain ⟨ε,η,τ,he,_,hτ,hg,hstep,hshort,herror⟩ := boundary_support_parameters hK hstrict
    hA m.pos (add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg p))) hδ hb hk
  obtain ⟨w'⟩ := hw u hu _ hξ τ hτ
  apply w'.impossible hdist hK hA hM hδ hH hD hbody hb hτ he.le hg hstep hshort
    hu' (hk.trans (hk'.trans hbc)).le herror
  intro q hq
  rw [add_comm k₂,sub_add_cancel]
  exact hmin hq

end TranslateModel
end
end FiniteRange.Games
