import FiniteRange.Games.Assembly.ObservedTreeVisitPolicy
import FiniteRange.Games.TreeVisitSpatial

/-! S1/S2. One observed hitting policy against all opponents supplies
the spatial comparisons for both actual values. -/
namespace FiniteRange.Games.TurnTree
noncomputable section
variable {A : Type*} {d : ℕ}

theorem observed_visit_comparisons (tree : TurnTree A) (q : A→Site d) {C M : ℝ}
    (hv : (∀ x y, y-x∈treeMoveGroup q →
        tree.ForcesObservedMinVisit q x y (C*dist (embed x) (embed y))) ∨
      (∀ x y, y-x∈treeMoveGroup q →
        tree.ForcesObservedMaxVisit q x y (C*dist (embed x) (embed y))))
    (g : Site d→A→ℝ) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (x y : Site d) (hxy : y-x∈treeMoveGroup q) :
    (∀ n, |tree.total q g n x-tree.total q g n y|≤2*M*C*dist (embed x) (embed y)) ∧
    (∀ r : ℝ, 0<r → r≤1 → |tree.discountValue q g r x-tree.discountValue q g r y|≤
      2*M*r*C*dist (embed x) (embed y)) := by
  have hh : tree.TreeLinearVisits q C :=
    hv.imp (fun h a b hab => (h a b hab).finite) (fun h a b hab => (h a b hab).finite)
  refine ⟨fun n => tree.treeLinearVisits_total q hM hh g hg n x y hxy,?_⟩
  intro r hr hr'
  exact tree.treeLinearVisits_discount q hM hh g hg _ hr hr'
    (tree.discountValue_bound q g hr hr' hM hg) (fun z => (tree.discountValue_fixed q g hr hr' hM hg z).symm)
    x y hxy

end
end FiniteRange.Games.TurnTree
