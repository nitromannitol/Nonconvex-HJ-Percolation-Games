import FiniteRange.Shared.LastPoint
import FiniteRange.Shared.Tangent
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! HJ G8 and Games H10 after their respective active-slope and boundary propositions.
Reflection is applied to the second boundary case only. -/
open Filter Set Topology
namespace FiniteRange.Shared

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V U : E → ℝ}

def reflect (f : E → ℝ) (p : E) := -f (-p)

def Boundary (V U : E → ℝ) : Prop :=
  ∀ p a b, a < b → ¬ Plateau V a → V p = a → b < U p → GapBody V U p a b

omit [NormedSpace ℝ E] in
theorem reflected_boundary (h : Boundary (reflect U) (reflect V)) (p : E) (a b : ℝ)
    (hab : a < b) (hb : ¬ Plateau U b) (hp : V p < a) (hp' : U p = b) :
    GapBody V U p a b := by
  have hn : ¬ Plateau (reflect U) (-b) := by
    rintro ⟨x,hx⟩
    apply hb
    refine ⟨-x, ?_⟩
    have ht : Tendsto (fun q : E => -q) (𝓝 (-x)) (𝓝 x) := by
      simpa only [neg_neg] using (continuous_neg.tendsto (-x))
    exact (ht.eventually hx).mono fun q hq => by simpa [reflect] using hq
  obtain ⟨K,hK,hi,hf⟩ := h (-p) (-b) (-a) (neg_lt_neg hab) hn
    (by simp [reflect,hp']) (by simpa [reflect] using hp)
  let e := Homeomorph.neg E
  refine ⟨e ⁻¹' K, e.isCompact_preimage.mpr hK, ?_, ?_⟩
  · rw [← e.preimage_interior]
    exact hi
  rw [← e.preimage_frontier]
  intro q hq
  obtain ⟨h₁,h₂⟩ := hf (-q) hq
  exact ⟨by simpa [reflect] using h₂, by simpa [reflect] using h₁⟩

theorem ray_norm (p e : E) (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => ‖p + t • e‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b+‖p‖)] with t ht
  have h := norm_sub_le (p + t • e) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one] at h
  linarith [le_abs_self t]

omit [NormedSpace ℝ E] in
theorem escapes_of_norm {γ : ℝ → E} (h : Tendsto (fun t => ‖γ t‖) atTop atTop) :
    Escapes γ := by
  intro K hK
  obtain ⟨b,hb⟩ := hK.bddAbove_image continuous_norm.continuousOn
  filter_upwards [h.eventually (eventually_gt_atTop b)] with t ht hmem
  exact ht.not_ge (hb (mem_image_of_mem _ hmem))

/-- In the coercive case no growth condition on the reflected field is used. -/
theorem coercive_equality [Nontrivial E] [TopologicalSpace.SeparableSpace E]
    {α : Type*} {F : Filter α} [F.NeBot] (X : E → α → ℝ)
    (hv : Continuous V) (hu : Continuous U) (hle : ∀ p, V p ≤ U p)
    (hV : ∀ p, Active V p → Tendsto (X p) F (𝓝 (V p)))
    (hU : ∀ p, Active U p → Tendsto (X p) F (𝓝 (U p)))
    (left : Boundary V U) (other : Boundary (reflect U) (reflect V))
    (growth : ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ V p) : U = V := by
  funext p
  refine le_antisymm (no_gap hv hu ?_ left (reflected_boundary other) ?_ p) (hle p)
  · intro q hq hq'
    exact tendsto_nhds_unique (hV q (fun h => hq ⟨q,h⟩)) (hU q (fun h => hq' ⟨q,h⟩))
  intro q a b _ hab _
  obtain ⟨e,he⟩ := exists_norm_eq E zero_le_one
  have ht := ray_norm q e he
  refine ⟨fun t => q + t • e, continuous_const.add (continuous_id.smul continuous_const),
    by simp, escapes_of_norm ht, ?_⟩
  obtain ⟨R,hR⟩ := growth b
  filter_upwards [ht.eventually (eventually_ge_atTop R)] with t h h'
  exact hab.not_ge ((hR _ h).trans h'.1)

end FiniteRange.Shared
