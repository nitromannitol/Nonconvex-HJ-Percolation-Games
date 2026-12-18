import FiniteRange.Games.TreeMean
import FiniteRange.Games.LayerLocality

/-! O4: the actual retained-tree horizon depends only on its reachable
Euclidean ball, with a measurable representation in that restriction. -/

open MeasureTheory

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace Ω] {d : ℕ}

theorem total_spatial_local (tree : TurnTree A) (q : A→Site d) (g g' : Site d→A→ℝ)
    {D : ℝ} (hD : 0≤D) (hm : ∀ l, ‖embed (q l)‖≤D) (n : ℕ) (x : Site d)
    (hpay : ∀ y, dist (embed y) (embed x)≤D*n → ∀ l, g y l=g' y l) :
    tree.total q g n x=tree.total q g' n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    congr 1
    funext l
    rw [hpay x (by simp; positivity) l]
    rw [ih (x+q l)]
    intro y hy a
    apply hpay y _ a
    have h := dist_triangle (embed y) (embed (x+q l)) (embed x)
    have hm' : dist (embed (x+q l)) (embed x)≤D := by
      rw [embed_add,dist_eq_norm,add_sub_cancel_left]
      exact hm l
    push_cast
    linarith only [h,hm',hy]

theorem tiltedTotal_restriction_measurable (tree : TurnTree A) (q : A→Site d) (p : Space d)
    (g : Ω→PayoffField (Site d) A Unit) {D : ℝ} (hD : 0≤D) (hm : ∀ l, ‖embed (q l)‖≤D)
    (n : ℕ) (x : Site d) :
    Measurable[restrictionSigma g {y | dist (embed y) (embed x)≤D*n}]
      (fun ω => tree.tiltedTotal q p (g ω) n x) := by
  classical
  let S : Set (Site d) := {y | dist (embed y) (embed x)≤D*n}
  let F : PayoffField (Site d) A Unit→ℝ := fun f => tree.tiltedTotal q p f n x
  have hF : Measurable F := tree.tiltedTotal_measurable q p id measurable_id n x
  have he : (fun ω => F (g ω))=fun ω => F (zeroOutside S (restrictField g S ω)) := by
    funext ω
    unfold F tiltedTotal
    apply tree.total_spatial_local q _ _ hD hm n x
    intro y hy l
    simp [zeroOutside,restrictField,show y∈S from hy]
  change Measurable[restrictionSigma g S] (fun ω => F (g ω))
  rw [he]
  have hr : Measurable[restrictionSigma g S] (restrictField g S) := by
    rw [restrictionSigma_comap]
    exact comap_measurable _
  exact (hF.comp (zeroOutside_measurable S)).comp hr

end TurnTree
end
end FiniteRange.Games
