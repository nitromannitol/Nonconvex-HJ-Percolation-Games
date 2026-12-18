import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Strictly convex thickenings of finite slope hulls, HJ G4 and Games H7. -/
open Set Metric
namespace FiniteRange.Shared
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {P δ : ℝ}

theorem convex_distance (hc : IsCompact K) (hn : K.Nonempty) (h : Convex ℝ K) :
    ConvexOn ℝ univ (fun x => infDist x K) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  obtain ⟨z,hz,hxz⟩ := hc.exists_infDist_eq_dist hn x
  obtain ⟨w,hw,hyw⟩ := hc.exists_infDist_eq_dist hn y
  refine (infDist_le_dist_of_mem (h hz hw ha hb hab)).trans ?_
  dsimp only
  rw [hxz, hyw, dist_eq_norm, dist_eq_norm, dist_eq_norm,
    add_sub_add_comm, ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
    smul_eq_mul,smul_eq_mul]

section
omit [InnerProductSpace ℝ E]
def gauge (K : Set E) (δ P : ℝ) (x : E) := infDist x K + (δ / P^2) * ‖x‖^2

def slopeBody (K : Set E) (δ P : ℝ) := {x | gauge K δ P x ≤ 2*δ}

theorem continuous_gauge : Continuous (gauge K δ P) :=
  (continuous_infDist_pt K).add (continuous_const.mul (continuous_norm.pow 2))

theorem closed_body : IsClosed (slopeBody K δ P) :=
  isClosed_le continuous_gauge continuous_const

theorem interior_body {x : E} (h : gauge K δ P x < 2*δ) : x ∈ interior (slopeBody K δ P) :=
  mem_interior_iff_mem_nhds.mpr <| Filter.mem_of_superset
    ((isOpen_lt (continuous_gauge (K := K) (P := P) (δ := δ))
      (continuous_const (y := 2*δ))).mem_nhds h) fun y hy =>
        (show gauge K δ P y < 2*δ from hy).le

end
theorem strict_body (hP : 0 < P) (hδ : 0 < δ) (hc : IsCompact K) (hn : K.Nonempty)
    (h : Convex ℝ K) : StrictConvex ℝ (slopeBody K δ P) := by
  have hsc : StrongConvexOn univ (2*(δ/P^2)) (gauge K δ P) := by
    rw [strongConvexOn_iff_convex, show 2*(δ/P^2)/2 = δ/P^2 by ring]
    simpa only [gauge, add_sub_cancel_right] using convex_distance hc hn h
  have hs := hsc.strictConvexOn (by positivity)
  intro x hx y hy hxy a b ha hb hab
  apply interior_body
  refine (hs.2 (mem_univ x) (mem_univ y) hxy ha hb hab).trans_le ?_
  change a * gauge K δ P x + b * gauge K δ P y ≤ 2*δ
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hx ha.le)
    (mul_le_mul_of_nonneg_left hy hb.le))
  rw [← add_mul, hab, one_mul]

section
omit [InnerProductSpace ℝ E]
theorem gauge_penalty (hP : 0 < P) (hδ : 0 < δ) {x : E} (hx : ‖x‖ ≤ P) :
    δ / P^2 * ‖x‖^2 ≤ δ := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2)
    (show 0 ≤ δ / P^2 by positivity)).trans ?_
  rw [div_mul_cancel₀ _ (by positivity)]

theorem hull_interior (hP : 0 < P) (hδ : 0 < δ) (hK : ∀ x ∈ K, ‖x‖ ≤ P) :
    K ⊆ interior (slopeBody K δ P) := by
  intro x hx
  apply interior_body
  rw [gauge,infDist_zero_of_mem hx]
  linarith [gauge_penalty hP hδ (hK x hx)]

theorem body_near (hδ : 0 < δ) {x : E} (hx : x ∈ slopeBody K δ P) :
    infDist x K ≤ 2*δ := by
  change infDist x K + δ / P^2 * ‖x‖^2 ≤ 2*δ at hx
  exact le_trans (le_add_of_nonneg_right (by positivity)) hx

theorem boundary_far (hP : 0 < P) (hδ : 0 < δ) {x : E} (hx : ‖x‖ ≤ P)
    (hf : x ∈ frontier (slopeBody K δ P)) : δ ≤ infDist x K := by
  by_contra! hn
  apply hf.2
  apply interior_body
  unfold gauge
  linarith [gauge_penalty hP hδ hx]

theorem compact_body [ProperSpace E] (hδ : 0 < δ) (hc : IsCompact K) (hn : K.Nonempty)
    (hK : ∀ x ∈ K, ‖x‖ ≤ P) : IsCompact (slopeBody K δ P) := by
  apply (isCompact_closedBall 0 (2*δ+P)).of_isClosed_subset closed_body
  intro x hx
  obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn x
  rw [mem_closedBall]
  apply (dist_triangle x y 0).trans
  rw [← he,dist_zero_right]
  exact add_le_add (body_near hδ hx) (hK y hy)

end
end
end FiniteRange.Shared
