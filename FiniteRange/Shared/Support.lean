import FiniteRange.Shared.Hull
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform control on support functions of compact strictly convex bodies.
A compact family of midpoints inside the body gives the needed estimate
without differentiating the support function or choosing a continuous inverse. -/
open Set Metric
open scoped RealInnerProductSpace
namespace FiniteRange.Shared
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {δ P ε : ℝ} {x y z : E}

def supportValue (K : Set E) (z : E) := sSup ((fun q => ⟪q,z⟫) '' K)

theorem inner_le_support (h : IsCompact K) (hx : x ∈ K) (z : E) :
    ⟪x,z⟫ ≤ supportValue K z :=
  le_csSup (h.bddAbove_image (continuous_id.inner continuous_const).continuousOn)
    (mem_image_of_mem _ hx)

theorem support_attained (h : IsCompact K) (hn : K.Nonempty) (z : E) :
    ∃ x ∈ K, supportValue K z = ⟪x,z⟫ := by
  obtain ⟨x,hx,he⟩ := h.exists_isMaxOn hn
    (show Continuous (fun q : E => ⟪q,z⟫) from continuous_id.inner continuous_const).continuousOn
  refine ⟨x,hx,le_antisymm (csSup_le (hn.image _) ?_) (inner_le_support h hx z)⟩
  rintro _ ⟨q,hq,rfl⟩
  exact he hq

theorem support_lower (h : IsCompact K) (hx : closedBall x δ ⊆ K) (hd : 0 < δ) (z : E) :
    ⟪x,z⟫ + δ*‖z‖ ≤ supportValue K z := by
  by_cases hz : z = 0
  · simpa [hz] using inner_le_support h (hx (mem_closedBall_self hd.le)) z
  have hn := norm_pos_iff.mpr hz
  have hm : x + (δ/‖z‖) • z ∈ closedBall x δ := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hn.ne']
  have hi := inner_le_support h (hx hm) z
  rwa [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_mul_norm,← mul_assoc,
    div_mul_cancel₀ _ hn.ne'] at hi

theorem support_frontier (h : IsCompact K) (hx : x ∈ K) (hz : z ≠ 0)
    (he : supportValue K z = ⟪x,z⟫) : x ∈ frontier K := by
  refine ⟨subset_closure hx,fun hi => ?_⟩
  obtain ⟨δ,hd,hb⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  linarith [support_lower h hb hd z,mul_pos hd (norm_pos_iff.mpr hz)]

theorem continuous_support (h : IsCompact K) (hn : K.Nonempty) (hb : ∀ x ∈ K, ‖x‖ ≤ P) :
    Continuous (supportValue K) := by
  have hp : 0 ≤ P := by obtain ⟨x,hx⟩ := hn; exact (norm_nonneg _).trans (hb _ hx)
  have ht (z w : E) : supportValue K z - supportValue K w ≤ P*dist z w := by
    obtain ⟨x,hx,he⟩ := support_attained h hn z
    rw [he,dist_eq_norm]
    refine (sub_le_sub_left (inner_le_support h hx w) _).trans ?_
    rw [← inner_sub_right]
    exact (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_right (hb _ hx) (norm_nonneg _))
  apply LipschitzWith.continuous (K := ⟨P,hp⟩)
  rw [lipschitzWith_iff_dist_le_mul]
  intro z w
  rw [Real.dist_eq,abs_le]
  change - (P * dist z w) ≤ supportValue K z - supportValue K w ∧ supportValue K z - supportValue K w ≤ P * dist z w
  refine ⟨?_,ht z w⟩
  have hi := ht w z
  rw [dist_comm w z] at hi
  linarith only [hi]

theorem midpoint_margin (h : IsCompact K) (hc : StrictConvex ℝ K) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, ε ≤ ‖x-y‖ →
      closedBall (((1:ℝ)/2) • x + ((1:ℝ)/2) • y) δ ⊆ K := by
  let A := (K ×ˢ K) ∩ {p : E × E | ε ≤ ‖p.1-p.2‖}
  let f := fun p : E × E => ((1:ℝ)/2) • p.1 + ((1:ℝ)/2) • p.2
  have hA : IsCompact A := (h.prod h).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  have hf : Continuous f := (continuous_const.smul continuous_fst).add
    (continuous_const.smul continuous_snd)
  have hs : f '' A ⊆ interior K := by
    rintro _ ⟨⟨x,y⟩,⟨⟨hx,hy⟩,hxy⟩,rfl⟩
    have hn : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (he.trans_le hxy))
    exact hc hx hy hn (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨δ,hd,hm⟩ := (hA.image hf).exists_cthickening_subset_open isOpen_interior hs
  refine ⟨δ,hd,fun x hx y hy hxy => ?_⟩
  exact (closedBall_subset_cthickening (mem_image_of_mem f
    (show (x,y) ∈ A from ⟨⟨hx,hy⟩,hxy⟩)) δ).trans (hm.trans interior_subset)

end
end FiniteRange.Shared
