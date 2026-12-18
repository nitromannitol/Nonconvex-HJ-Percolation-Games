import FiniteRange.Games.CleanPlan
import FiniteRange.Games.TreePaths

/-! O4. Fix the minimizing plan, keeping all maximizing decisions and
chance branches. Mark each actual realized leaf by whether a discarded
decision occurred on its history. This tree is an observed decision tree
of the same block, with the actual interruption indicator. -/

open scoped Classical
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A : Type*}

def responseTree (f : A→ℝ) : (tree : TurnTree A) → MinTurnPlan tree → Bool → TurnTree (A×Bool)
  | .leaf a, _, b => .leaf (a,b)
  | .maxChoice n child,.maxChoice q,b =>
    .maxChoice n (fun i => responseTree f (child i) (q i)
      (b || decide ((child i).value f≠value f (.maxChoice n child))))
  | .minChoice n child,.minChoice i q,b =>
    responseTree f (child i) q (b || decide ((child i).value f≠value f (.minChoice n child)))
  | .chance n w hw mass child,.chance q,b =>
    .chance n w hw mass (fun i => responseTree f (child i) (q i) b)

theorem responseTree_allLeaves (tree : TurnTree A) (f : A→ℝ) (q : MinTurnPlan tree) (b : Bool)
    (P : A→Prop) (h : tree.AllLeaves P) :
    (tree.responseTree f q b).AllLeaves (fun a => P a.1) := by
  induction tree generalizing b with
  | leaf a => cases q; exact h
  | maxChoice n child ih =>
    cases q with | maxChoice q =>
    exact fun i => ih i (q i) _ (h i)
  | minChoice n child ih =>
    cases q with | minChoice i q =>
    exact ih i q _ (h i)
  | chance n w hw mass child ih =>
    cases q with | chance q =>
    exact fun i => ih i (q i) _ (h i)

theorem value_le_responseTree (tree : TurnTree A) (f r : A→ℝ) (q : MinTurnPlan tree) (b : Bool) :
    tree.value r≤(tree.responseTree f q b).value (fun a => r a.1) := by
  induction tree generalizing b with
  | leaf a => cases q; rfl
  | maxChoice n child ih =>
    cases q with | maxChoice q =>
    exact finiteMax_mono (fun i => ih i (q i) _)
  | minChoice n child ih =>
    cases q with | minChoice i q =>
    exact (finiteMin_le (fun i => (child i).value r) i).trans (ih i q _)
  | chance n w hw mass child ih =>
    cases q with | chance q =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (q i) _) (hw i)

def flagPlanValue (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    (b : Bool) (r : A×Bool→ℝ) : ℝ :=
  tree.planValue (fun a => r (a,true)) p q+
    (if b then 0 else tree.cleanPlanValue f (fun a => r (a,false)) p q-
      tree.cleanPlanValue f (fun a => r (a,true)) p q)

theorem responseTree_attained (tree : TurnTree A) (f : A→ℝ) (q : MinTurnPlan tree) (b : Bool)
    (r : A×Bool→ℝ) : ∃ p : MaxTurnPlan tree,
    (tree.responseTree f q b).value r=tree.flagPlanValue f p q b r := by
  induction tree generalizing b with
  | leaf a =>
    cases q
    refine ⟨.leaf a,?_⟩
    cases b <;> simp [responseTree,value,flagPlanValue,planValue,cleanPlanValue] <;> ring
  | maxChoice n child ih =>
    cases q with | maxChoice q =>
    let i := argmax (fun i => ((child i).responseTree f (q i)
      (b || decide ((child i).value f≠value f (.maxChoice n child)))).value r)
    obtain ⟨p,hp⟩ := ih i (q i) (b || decide ((child i).value f≠value f (.maxChoice n child)))
    refine ⟨.maxChoice i p,?_⟩
    change ((child i).responseTree f (q i) _).value r=_
    rw [hp]
    cases b <;> by_cases h : (child i).value f=value f (.maxChoice n child) <;>
      simp [flagPlanValue,planValue,cleanPlanValue,h]
  | minChoice n child ih =>
    cases q with | minChoice i q =>
    obtain ⟨p,hp⟩ := ih i q (b || decide ((child i).value f≠value f (.minChoice n child)))
    let other : ∀ j, MaxTurnPlan (child j) := fun j => if h : j=i then h.symm ▸ p else (child j).maxPlan f
    refine ⟨.minChoice other,?_⟩
    change ((child i).responseTree f q _).value r=_
    rw [hp]
    cases b <;> by_cases h : (child i).value f=value f (.minChoice n child) <;>
      simp [flagPlanValue,planValue,cleanPlanValue,h,other]
  | chance n w hw mass child ih =>
    cases q with | chance q =>
    choose p hp using fun i => ih i (q i) b
    refine ⟨.chance p,?_⟩
    change (∑ i,w i*((child i).responseTree f (q i) b).value r)=_
    simp only [hp,flagPlanValue,planValue,cleanPlanValue]
    cases b <;> simp [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem cleanPlanValue_add (tree : TurnTree A) (f r s : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.cleanPlanValue f (fun a => r a+s a) p q=tree.cleanPlanValue f r p q+tree.cleanPlanValue f s p q := by
  induction tree with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [cleanPlanValue]; split <;> simp [ih]
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [cleanPlanValue]; split <;> simp [ih]
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [cleanPlanValue,ih,mul_add,Finset.sum_add_distrib]

theorem cleanPlanValue_mul (tree : TurnTree A) (f r : A→ℝ) (c : ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.cleanPlanValue f (fun a => c*r a) p q=c*tree.cleanPlanValue f r p q := by
  induction tree with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [cleanPlanValue]; split <;> simp [ih]
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [cleanPlanValue]; split <;> simp [ih]
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [cleanPlanValue,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

end TurnTree
end
end FiniteRange.Games
