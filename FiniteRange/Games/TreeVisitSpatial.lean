import FiniteRange.Games.TreeVisitDiscount
import FiniteRange.Games.TreeSlope

/-! S1/S2/H1: on the move-lattice cosets of an observed turn tree,
one fixed player's linear visit bound gives the actual spatial
comparison at every tilt and horizon, and for the normalized
discount fixed point. -/

namespace FiniteRange.Games
noncomputable section
namespace TurnTree

variable {A : Type*} {X : Type*} [AddCommGroup X]

theorem minTreeVisit_iff (tree : TurnTree A) (q : A→X) (x y : X) (C : ℝ) :
    tree.MinTreeVisit q x y C ↔ ∀ n,tree.hittingValue q y n x≤C := by
  constructor
  · intro h n
    exact tree.hittingValue_le_of_minPlan q y x n (h n)
  · intro h n
    let f := fun w : List A => (hittingTurns q y x w:ℝ)
    refine ⟨(tree.pathTree n).minPlan f,fun p=>?_⟩
    exact (minPlan_guarantee f (tree.pathTree n) p).trans (by rw [← hittingValue_pathTree]; exact h n)

variable {d : ℕ}

def treeMoveGroup (q : A→Site d) : AddSubgroup (Site d) :=
  AddSubgroup.closure (Set.range q)

def TreeLinearVisits (tree : TurnTree A) (q : A→Site d) (C : ℝ) : Prop :=
  (∀ x y : Site d, y-x∈treeMoveGroup q → tree.MinTreeVisit q x y (C*dist (embed x) (embed y))) ∨
  (∀ x y : Site d, y-x∈treeMoveGroup q → tree.MaxTreeVisit q x y (C*dist (embed x) (embed y)))

theorem treeLinearVisits_total (tree : TurnTree A) (q : A→Site d) {C M : ℝ} (hM : 0≤M)
    (hvisit : tree.TreeLinearVisits q C) (g : Site d→A→ℝ) (hpay : ∀ x a, |g x a|≤M)
    (n : ℕ) (x y : Site d) (hxy : y-x∈treeMoveGroup q) :
    |tree.total q g n x-tree.total q g n y|≤2*M*C*dist (embed x) (embed y) := by
  have hyx : x-y∈treeMoveGroup q := by
    rw [← neg_sub]
    exact (treeMoveGroup q).neg_mem hxy
  rcases hvisit with h|h
  · have h₁ := (h x y hxy).total_comparison g hM hpay n
    have h₂ := (h y x hyx).total_comparison g hM hpay n
    rw [dist_comm (embed y) (embed x)] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  · have h₁ := (h x y hxy).total_comparison g hM hpay n
    have h₂ := (h y x hyx).total_comparison g hM hpay n
    rw [dist_comm (embed y) (embed x)] at h₂
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem treeLinearVisits_discount (tree : TurnTree A) (q : A→Site d) {C M rate : ℝ} (hM : 0≤M)
    (hvisit : tree.TreeLinearVisits q C) (g : Site d→A→ℝ) (hpay : ∀ x a, |g x a|≤M)
    (V : Site d→ℝ) (hr : 0<rate) (hr' : rate≤1) (hV : ∀ x, |V x|≤M)
    (hfix : ∀ x, V x=tree.value (fun l=>rate*g x l+(1-rate)*V (x+q l)))
    (x y : Site d) (hxy : y-x∈treeMoveGroup q) :
    |V x-V y|≤2*M*rate*C*dist (embed x) (embed y) := by
  have hyx : x-y∈treeMoveGroup q := by
    rw [← neg_sub]
    exact (treeMoveGroup q).neg_mem hxy
  rcases hvisit with h|h
  · have h₁ := (h x y hxy).discount_comparison g V hM hr hr' hpay hV hfix
    have h₂ := (h y x hyx).discount_comparison g V hM hr hr' hpay hV hfix
    rw [dist_comm (embed y) (embed x)] at h₂
    exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩
  · have h₁ := (h x y hxy).discount_comparison g V hM hr hr' hpay hV hfix
    have h₂ := (h y x hyx).discount_comparison g V hM hr hr' hpay hV hfix
    rw [dist_comm (embed y) (embed x)] at h₂
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

theorem treeLinearVisits_tilted_total (tree : TurnTree A) (q : A→Site d) {C M D R : ℝ}
    (hM : 0≤M) (hD : 0≤D) (hR : 0≤R) (hm : ∀ a, ‖embed (q a)‖≤D)
    (hvisit : tree.TreeLinearVisits q C) (g : PayoffField (Site d) A Unit)
    (hpay : ∀ x a, |g x a ()|≤M) (p : Space d) (hp : ‖p‖≤R)
    (n : ℕ) (x y : Site d) (hxy : y-x∈treeMoveGroup q) :
    |tree.tiltedTotal q p g n x-tree.tiltedTotal q p g n y|≤2*(M+D*R)*C*dist (embed x) (embed y) := by
  apply tree.treeLinearVisits_total q (show 0≤M+D*R by positivity) hvisit _ _ n x y hxy
  intro x a
  have hcost := (linearPotential_bound p (q a)).trans (mul_le_mul hp (hm a) (norm_nonneg _) hR)
  exact (abs_sub _ _).trans (by linarith only [hpay x a,hcost])

end TurnTree
end
end FiniteRange.Games
