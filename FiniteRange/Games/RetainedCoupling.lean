import FiniteRange.Games.CleanPlan
import FiniteRange.Games.CanonicalRetained

/-! O4: an actual Min plan that follows an arbitrary retained plan
until Max first discards an optimal child, then optimizes the pure
tilt. Every full Max plan has a hypothetical retained completion;
their clean-payoff difference is a positive linear contribution of
the interrupted paths. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

def retainedIso {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) :
    Fin (s.card-1+1) ≃ ↥s :=
  (s.orderIsoOfFin (by have h := hs.card_pos; omega)).toEquiv

theorem retainedIso_val {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) (j : Fin (s.card-1+1)) :
    (retainedIso s hs j).val=retainedIndex s hs j := rfl

theorem retainedIndex_surj {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) (i : Fin (n+1)) (hi : i∈s) :
    ∃ j, retainedIndex s hs j=i := by
  obtain ⟨j,hj⟩ := (retainedIso s hs).surjective ⟨i,hi⟩
  exact ⟨j,congrArg Subtype.val hj⟩

/-- The lift switches to the genuine pure minimizing plan after a
discarded Max choice. Before a discarded choice, the retained and full
paths have identical payments. -/
theorem retained_min_lift (tree : TurnTree A) (f : A→ℝ) (q : MinTurnPlan (tree.orderedRetained f)) :
    ∃ Q : MinTurnPlan tree, ∀ p : MaxTurnPlan tree, ∃ P : MaxTurnPlan (tree.orderedRetained f),
      tree.minDecisionCharge f id p Q=0 ∧
      ∀ r s : A→ℝ, (∀ a, r a≤s a) →
        (tree.orderedRetained f).planValue r P q-tree.cleanPlanValue f r p Q≤
        (tree.orderedRetained f).planValue s P q-tree.cleanPlanValue f s p Q := by
  classical
  induction tree with
  | leaf l =>
    cases q
    refine ⟨.leaf l,fun p => ?_⟩
    cases p
    exact ⟨.leaf l,rfl,fun r s _ => by simp [orderedRetained,planValue,cleanPlanValue]⟩
  | maxChoice n child ih =>
    let S := maxOptimalSet f child
    let hS := maxOptimalSet_nonempty f child
    let e := retainedIso S hS
    let idx := retainedIndex S hS
    change MinTurnPlan (.maxChoice (S.card-1) (fun j => (child (idx j)).orderedRetained f)) at q
    cases q with | maxChoice q =>
    have hQ (j : Fin (S.card-1+1)) := ih (idx j) (q j)
    choose Q hQ using hQ
    have he (i : Fin (n+1)) (hi : i∈S) : idx (e.symm ⟨i,hi⟩)=i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
    let Q' (i : Fin (n+1)) : MinTurnPlan (child i) :=
      if hi : i∈S then cast (congrArg (fun i => MinTurnPlan (child i)) (he i hi)) (Q (e.symm ⟨i,hi⟩))
      else (child i).minPlan f
    have hQ' (j : Fin (S.card-1+1)) : Q' (idx j)=Q j := by
      have hj : idx j∈S := retainedIndex_mem S hS j
      have hidx : e.symm ⟨idx j,hj⟩=j := by
        have h : (⟨idx j,hj⟩:↥S)=e j := Subtype.ext rfl
        rw [h,e.symm_apply_apply]
      unfold Q'
      rw [dif_pos hj]
      have hq : HEq (Q (e.symm ⟨idx j,hj⟩)) (Q j) := by rw [hidx]
      exact eq_of_heq ((cast_heq _ _).trans hq)
    refine ⟨.maxChoice Q',fun p => ?_⟩
    cases p with | maxChoice i p =>
    by_cases hi : i∈S
    · obtain ⟨j,rfl⟩ := retainedIndex_surj S hS i hi
      obtain ⟨P,hcharge,hmono⟩ := hQ j p
      refine ⟨.maxChoice j P,?_,?_⟩
      · change (child (idx j)).minDecisionCharge f id p (Q' (idx j))=0
        rw [hQ']
        exact hcharge
      · intro r s hrs
        have hj := (Finset.mem_filter.mp (retainedIndex_mem S hS j)).2
        have hj' : (child (idx j)).value f=value f (.maxChoice n child) := hj
        simp only [orderedRetained,keepMaxNode,planValue,cleanPlanValue]
        change ((child (idx j)).orderedRetained f).planValue r P (q j)-
          (if (child (idx j)).value f=value f (.maxChoice n child) then (child (idx j)).cleanPlanValue f r p (Q' (idx j)) else 0) ≤
          ((child (idx j)).orderedRetained f).planValue s P (q j)-
          (if (child (idx j)).value f=value f (.maxChoice n child) then (child (idx j)).cleanPlanValue f s p (Q' (idx j)) else 0)
        simp only [hj',if_true,hQ']
        exact hmono r s hrs
    · refine ⟨(TurnTree.maxChoice (S.card-1) (fun j => (child (idx j)).orderedRetained f)).maxPlan (fun _=>0),?_,?_⟩
      · simp only [minDecisionCharge,Q',dif_neg hi,(child i).minPlan_charge_zero f p]
      · intro r s hrs
        have hn : (child i).value f≠value f (.maxChoice n child) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        simp only [cleanPlanValue,hn,if_false,sub_zero]
        exact (TurnTree.maxChoice (S.card-1) (fun j => (child (idx j)).orderedRetained f)).planValue_mono _ _ hrs
  | minChoice n child ih =>
    let S := minOptimalSet f child
    let hS := minOptimalSet_nonempty f child
    let idx := retainedIndex S hS
    change MinTurnPlan (.minChoice (S.card-1) (fun j => (child (idx j)).orderedRetained f)) at q
    cases q with | minChoice j q =>
    obtain ⟨Q,hQ⟩ := ih (idx j) q
    refine ⟨.minChoice (idx j) Q,fun p => ?_⟩
    cases p with | minChoice p =>
    obtain ⟨P,hcharge,hmono⟩ := hQ (p (idx j))
    let P' (i : Fin (S.card-1+1)) : MaxTurnPlan ((child (idx i)).orderedRetained f) :=
      if h : i=j then cast (congrArg (fun i => MaxTurnPlan ((child (idx i)).orderedRetained f)) h.symm) P
      else ((child (idx i)).orderedRetained f).maxPlan (fun _=>0)
    have hP : P' j=P := by simp [P']
    have hj : (child (idx j)).value f=value f (.minChoice n child) := (Finset.mem_filter.mp (retainedIndex_mem S hS j)).2
    refine ⟨.minChoice P',?_,?_⟩
    · simp only [minDecisionCharge,id_eq,hj,sub_self,zero_add,hcharge]
    · intro r s hrs
      simpa only [orderedRetained,keepMinNode,planValue,cleanPlanValue,hj,if_true,hP] using hmono r s hrs
  | chance n w hw mass child ih =>
    change MinTurnPlan (.chance n w hw mass (fun i => (child i).orderedRetained f)) at q
    cases q with | chance q =>
    have hQ (i : Fin (n+1)) := ih i (q i)
    choose Q hQ using hQ
    refine ⟨.chance Q,fun p => ?_⟩
    cases p with | chance p =>
    choose P hP using fun i => hQ i (p i)
    refine ⟨.chance P,?_,?_⟩
    · simp only [minDecisionCharge,fun i => (hP i).1,mul_zero,Finset.sum_const_zero]
    · intro r s hrs
      simp only [orderedRetained,planValue,cleanPlanValue,← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub,← mul_sub]
      exact mul_le_mul_of_nonneg_left ((hP i).2 r s hrs) (hw i)

end TurnTree
end
end FiniteRange.Games
