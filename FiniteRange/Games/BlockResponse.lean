import FiniteRange.Games.TaggedResponse
import FiniteRange.Games.RetainedBlocks

/-! O4: the genuine finite game, played in fixed blocks with a fixed
state-dependent Min plan for every block, is bounded by the maximum
over the response tree of the corresponding play histories. -/

namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

theorem total_split (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (l n : ℕ) (x : X) :
    tree.total q g (l+n) x=(tree.pathTree l).value
      (fun w => pathPay q g x w+tree.total q g n (pathEnd q x w)) := by
  induction l generalizing x with
  | zero => simp [pathTree,value,pathPay,pathEnd]
  | succ l ih =>
    rw [show l+1+n=l+n+1 by omega,total,pathTree_total_terminal]
    simp_rw [ih]

def blockResponse (block : TurnTree (List A)) (q : A→X) (f : List A→ℝ)
    (Q : X→MinTurnPlan block) : ℕ→X→TurnTree (List (List A×Bool))
  | 0,_ => .leaf []
  | B+1,x => (block.responseTree f (Q x) false).bind
      (fun a => (blockResponse block q f Q B (pathEnd q x a.1)).map (List.cons a))

def historySum (q : A→X) (pay : X→List A×Bool→ℝ) (x : X) : List (List A×Bool)→ℝ
  | [] => 0
  | a::w => pay x a+historySum q pay (pathEnd q x a.1) w

theorem blockResponse_sum_value (block : TurnTree (List A)) (q : A→X) (f : List A→ℝ)
    (Q : X→MinTurnPlan block) (pay : X→List A×Bool→ℝ) (B : ℕ) (x : X) :
    (block.blockResponse q f Q (B+1) x).value (historySum q pay x)=
    (block.responseTree f (Q x) false).value (fun a => pay x a+
      (block.blockResponse q f Q B (pathEnd q x a.1)).value (historySum q pay (pathEnd q x a.1))) := by
  rw [blockResponse,value_bind]
  congr 1
  funext a
  rw [value_map]
  simp only [Function.comp_def,historySum]
  simp_rw [add_comm (pay x a)]
  rw [value_add_const]

theorem blockResponse_nonpos (block : TurnTree (List A)) (q : A→X) (f : List A→ℝ)
    (Q : X→MinTurnPlan block) (pay : X→List A×Bool→ℝ)
    (h : ∀ x, (block.responseTree f (Q x) false).value (pay x)≤0) (B : ℕ) (x : X) :
    (block.blockResponse q f Q B x).value (historySum q pay x)≤0 := by
  induction B generalizing x with
  | zero => rfl
  | succ B ih =>
    rw [blockResponse_sum_value]
    exact ((block.responseTree f (Q x) false).value_mono
      (g := pay x) (fun a => add_le_of_nonpos_right (ih (pathEnd q x a.1)))).trans (h x)

theorem total_le_blockResponse (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (l B : ℕ)
    (f : List A→ℝ) (Q : X→MinTurnPlan (tree.pathTree l)) (x : X) :
    tree.total q g (l*B) x≤
      ((tree.pathTree l).blockResponse q f Q B x).value (historySum q (fun y a => pathPay q g y a.1) x) := by
  induction B generalizing x with
  | zero => simp [blockResponse,historySum,value,total]
  | succ B ih =>
    rw [Nat.mul_succ,add_comm (l*B) l,tree.total_split,blockResponse_sum_value]
    apply ((tree.pathTree l).value_le_responseTree f _ (Q x) false).trans
    exact ((tree.pathTree l).responseTree f (Q x) false).value_mono fun a =>
      add_le_add_right (ih (pathEnd q x a.1)) _

theorem blockResponse_lengths (block : TurnTree (List A)) (q : A→X) (f : List A→ℝ)
    (Q : X→MinTurnPlan block) (l B : ℕ) (x : X) (h : block.AllLeaves (fun w => w.length=l)) :
    (block.blockResponse q f Q B x).AllLeaves (fun w => w.length=B ∧ ∀ a∈w, a.1.length=l) := by
  induction B generalizing x with
  | zero => simp [blockResponse,AllLeaves]
  | succ B ih =>
    rw [blockResponse,allLeaves_bind]
    apply (block.responseTree f (Q x) false).allLeaves_imp
      (block.responseTree_allLeaves f (Q x) false _ h)
    intro a ha
    rw [allLeaves_map]
    apply (block.blockResponse q f Q B (pathEnd q x a.1)).allLeaves_imp (ih _)
    intro w hw
    exact ⟨by simp [hw.1],by intro b hb; rcases List.mem_cons.mp hb with rfl|hb; exact ha; exact hw.2 _ hb⟩

theorem value_le_allLeaves (tree : TurnTree A) (f g : A→ℝ) (h : tree.AllLeaves (fun a => f a≤g a)) :
    tree.value f≤tree.value g := by
  induction tree with
  | leaf a => exact h
  | maxChoice n child ih => exact finiteMax_mono (fun i => ih i (h i))
  | minChoice n child ih => exact finiteMin_mono (fun i => ih i (h i))
  | chance n w hw mass child ih =>
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i (h i)) (hw i))

def blockAt (w : List (List A×Bool)) (i : ℕ) : List A×Bool := w[i]?.getD ([],false)

def blockStarts (q : A→X) (x : X) (w : List (List A×Bool)) : ℕ→X
  | 0 => x
  | i+1 => pathEnd q (blockStarts q x w i) (blockAt w i).1

theorem blockStarts_cons (q : A→X) (x : X) (a : List A×Bool) (w : List (List A×Bool)) (i : ℕ) :
    blockStarts q x (a::w) (i+1)=blockStarts q (pathEnd q x a.1) w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change pathEnd q (blockStarts q x (a::w) (i+1)) (blockAt (a::w) (i+1)).1=_
    rw [ih]
    rfl

theorem historySum_indices (q : A→X) (pay : X→List A×Bool→ℝ) (x : X) (w : List (List A×Bool)) :
    historySum q pay x w=∑ i∈Finset.range w.length,pay (blockStarts q x w i) (blockAt w i) := by
  induction w generalizing x with
  | nil => simp [historySum]
  | cons a w ih =>
    rw [List.length_cons,Finset.sum_range_succ',historySum,ih]
    simp only [blockStarts_cons]
    change pay x a+∑ i∈Finset.range w.length,pay (blockStarts q (pathEnd q x a.1) w i) (blockAt w i)=_
    simp only [blockStarts,blockAt,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    exact add_comm _ _

theorem blockAt_length (w : List (List A×Bool)) {l : ℕ} (h : ∀ a∈w, a.1.length=l) (i : ℕ) :
    (blockAt w i).1.length≤l := by
  by_cases hi : i<w.length
  · have hm := h w[i] (List.getElem_mem hi)
    simpa [blockAt,List.getElem?_eq_getElem hi] using hm.le
  · simp [blockAt,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem blockAt_length_eq (w : List (List A×Bool)) {l : ℕ} (h : ∀ a∈w, a.1.length=l)
    (i : ℕ) (hi : i<w.length) :
    (blockAt w i).1.length=l := by
  simpa [blockAt,List.getElem?_eq_getElem hi] using h w[i] (List.getElem_mem hi)

end TurnTree
end
end FiniteRange.Games
