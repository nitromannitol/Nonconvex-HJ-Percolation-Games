import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-! Tangent slopes and extension to active slopes (HJ A5 and Games H3). -/
open Metric Set Filter Topology
namespace FiniteRange.Shared
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → ℝ} {p : E}

def Active (U : E → ℝ) (p : E) : Prop := ¬ ∀ᶠ q in 𝓝 p, U q = U p

def Tangent (U : E → ℝ) (p : E) : Prop :=
  ∃ (r : ℝ) (e : E), 0 < r ∧ r < 1 ∧ ‖e‖ = 1 ∧ ∀ q ∈ ball (p + r • e) r, U q < U p

omit [NormedSpace ℝ E] in
theorem active_in_preconnected (hu : Continuous U) {s : Set E}
    (hc : IsPreconnected s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hne : U x ≠ U y) :
    ∃ p ∈ s, Active U p := by
  by_contra! h
  let t := {q | U q = U x}
  have hi : ∀ z ∈ s, z ∈ t → z ∈ interior t := by
    intro z hz ht
    have he : ∀ᶠ q in 𝓝 z, U q = U z := not_not.mp (h z hz)
    exact mem_interior_iff_mem_nhds.mpr (he.mono fun _ hq => hq.trans ht)
  have ho : IsOpen tᶜ := (isClosed_eq hu continuous_const).isOpen_compl
  have cover : s ⊆ interior t ∪ tᶜ := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun hn => hi z hz (not_not.mp hn)
  obtain ⟨z,_,hz,hnz⟩ := hc _ _ isOpen_interior ho cover
    ⟨x,hx,hi x hx rfl⟩ ⟨y,hy,hne.symm⟩
  exact hnz (interior_subset hz)

variable [ProperSpace E]

private theorem tangent_near (hu : Continuous U) {x y : E}
    (hxy : U x < U y) (hd : dist x y < 1) :
    ∃ z, dist x z ≤ dist x y ∧ Tangent U z := by
  let s := {q | U y ≤ U q}
  have hc : IsClosed s := isClosed_le continuous_const hu
  have hy : y ∈ s := le_refl (U y)
  obtain ⟨z,hz,hmin⟩ := hc.exists_infDist_eq_dist ⟨y,hy⟩ x
  have hle : dist x z ≤ dist x y := hmin.ge.trans (infDist_le_dist_of_mem hy)
  have hpos : 0 < dist x z := dist_pos.mpr (by
    rintro rfl
    exact hxy.not_ge hz)
  let e := (dist x z)⁻¹ • (x-z)
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hpos.ne']
  have hcenter : z + dist x z • e = x := by
    unfold e
    rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
  refine ⟨z,hle,dist x z,e,hpos,hle.trans_lt hd,he,?_⟩
  rw [hcenter]
  intro q hq
  have hn : q ∉ s := by
    intro hm
    have h := infDist_le_dist_of_mem (x := x) hm
    rw [hmin, dist_comm x q] at h
    exact (mem_ball.mp hq).not_ge h
  exact (lt_of_not_ge hn).trans_le hz

theorem active_mem_closure (hu : Continuous U) (hp : Active U p) :
    p ∈ closure {q | Tangent U q} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hm : 0 < min 1 (ε/2) := lt_min one_pos (by linarith)
  have hq : ∃ q ∈ ball p (min 1 (ε/2)), U q ≠ U p := by
    by_contra! h
    exact hp (mem_of_superset (ball_mem_nhds p hm) h)
  obtain ⟨q,hq,hn⟩ := hq
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_ball.mp hq)
  rcases hn.lt_or_gt with h | h
  · obtain ⟨z,hd,hz⟩ := tangent_near hu h h1
    exact ⟨z,hz,by linarith [dist_triangle p q z, dist_comm p q]⟩
  · obtain ⟨z,hd,hz⟩ := tangent_near hu h (by rwa [dist_comm])
    exact ⟨z,hz,by linarith [dist_comm p q]⟩

theorem tangent_in_ball (hu : Continuous U) {x y : E} {r : ℝ}
    (hx : x ∈ ball p r) (hy : y ∈ ball p r) (hne : U x ≠ U y) :
    ∃ z ∈ ball p r, Tangent U z := by
  obtain ⟨q,hq,ha⟩ := active_in_preconnected hu isPreconnected_ball hx hy hne
  exact mem_closure_iff_nhds.mp (active_mem_closure hu ha) _ (isOpen_ball.mem_nhds hq)

end FiniteRange.Shared
