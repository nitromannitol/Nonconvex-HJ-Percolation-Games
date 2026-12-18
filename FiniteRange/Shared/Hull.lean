import FiniteRange.Shared.SlopeList
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Module.Connected

/-! Transferring margins to a convex slope hull and its thickening.
Works also in a subspace of the ambient lattice space. -/
open Set Metric
open scoped RealInnerProductSpace
namespace FiniteRange.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {δ P r a : ℝ} {K L : Set E} {q : ℕ → E} {p z : E} {n : ℕ}

theorem hull_margin (h : ∀ i ≤ n, ⟪q i,z⟫ + r ≤ a) :
    ∀ x ∈ slopeHull q n, ⟪x,z⟫ + r ≤ a := by
  apply convexHull_min
  · rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  intro x hx y hy u v hu hv huv
  change ⟪x,z⟫ + r ≤ a at hx
  change ⟪y,z⟫ + r ≤ a at hy
  change ⟪u • x + v • y,z⟫ + r ≤ a
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hx hu,mul_le_mul_of_nonneg_left hy hv,
    congrArg (fun t => t*(a-r)) huv]

theorem body_margin (hδ : 0 < δ) (h : ∀ i ≤ n, ⟪q i,z⟫ + 4*δ*‖z‖ ≤ a)
    {x : E} (hx : x ∈ slopeBody (slopeHull q n) δ P) :
    ⟪x,z⟫ + 2*δ*‖z‖ ≤ a := by
  obtain ⟨w,hw,he⟩ := (slopeHull_compact q n).exists_infDist_eq_dist
    ⟨q n,slopeHull_mem q le_rfl⟩ x
  have hd := body_near hδ hx
  rw [he,dist_eq_norm] at hd
  have ht := (real_inner_le_norm (x-w) z).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg z))
  rw [inner_sub_left] at ht
  linarith [hull_margin h w hw]

theorem SlopeList.next_margin (hs : SlopeList L p δ P q n) (hδ : 0 < δ) {j : ℕ}
    (hj : j < n) (h : ∀ i ≤ j, ⟪q i,z⟫ + 4*δ*‖z‖ ≤ a) :
    ⟪q (j+1),z⟫ ≤ a := by
  have hx := closed_body.frontier_subset (hs.step j hj)
  have hm := body_margin hδ h hx
  linarith [mul_nonneg hδ.le (norm_nonneg z)]

theorem sphere_bound (hr : 0 < r) {x : E} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z : E, ‖z‖ = r → ⟪x,z⟫ ≤ ⟪p,z⟫ + C*r) : ‖x-p‖ ≤ C := by
  by_cases hx : x = p
  · simpa [hx] using hc
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let z := (r/‖x-p‖) • (x-p)
  have hz : ‖z‖ = r := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have he : ⟪x-p,z⟫ = r * ‖x-p‖ := by
    unfold z
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [inner_sub_left] at he
  exact le_of_mul_le_mul_left (by linarith [h z hz]) hr

omit [InnerProductSpace ℝ E] in
theorem continuous_sign {f : E → ℝ} (h : Continuous f)
    (hc : IsPreconnected K) (hf : ∀ x ∈ K, f x ≠ a) :
    (∀ x ∈ K, f x < a) ∨ ∀ x ∈ K, a < f x := by
  by_cases hs : ∀ x ∈ K, f x < a
  · exact Or.inl hs
  push Not at hs
  obtain ⟨x,hx,hx'⟩ := hs
  right
  intro y hy
  by_contra! hyn
  obtain ⟨w,hw,hw'⟩ := hc.intermediate_value hy hx h.continuousOn ⟨hyn,hx'⟩
  exact hf w hw hw'

theorem frontier_connected (hd : 1 < Module.rank ℝ E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hp : p ∈ interior K) : IsConnected (frontier K) := by
  obtain ⟨e,_,_,he⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc ⟨p,hp⟩ hK.isBounded
  have hs := isConnected_sphere hd (0 : E) zero_le_one
  rw [← he] at hs
  simpa using hs.image e.symm e.symm.continuous.continuousOn

end FiniteRange.Shared
