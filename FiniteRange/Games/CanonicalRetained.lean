import FiniteRange.Games.TreeForms
import Mathlib.Data.Finset.Sort

/-! O4: canonical ordering of all retained children. This version makes
stability of the entire retained tree under a fixed weak ordering of
subtree forms an exact equality of trees. -/

open scoped Classical RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def maxOptimalSet (f : A→ℝ) {n : ℕ} (child : Fin (n+1)→TurnTree A) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => (child i).value f=finiteMax (fun j => (child j).value f)

def minOptimalSet (f : A→ℝ) {n : ℕ} (child : Fin (n+1)→TurnTree A) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => (child i).value f=finiteMin (fun j => (child j).value f)

theorem maxOptimalSet_nonempty (f : A→ℝ) {n : ℕ} (child : Fin (n+1)→TurnTree A) :
    (maxOptimalSet f child).Nonempty := ⟨argmax (fun i => (child i).value f),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem minOptimalSet_nonempty (f : A→ℝ) {n : ℕ} (child : Fin (n+1)→TurnTree A) :
    (minOptimalSet f child).Nonempty := ⟨argmin (fun i => (child i).value f),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

def retainedIndex {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) : Fin (s.card-1+1)→Fin (n+1) :=
  s.orderEmbOfFin (by have h := hs.card_pos; omega)

theorem retainedIndex_mem {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) (i : Fin (s.card-1+1)) :
    retainedIndex s hs i∈s := s.orderEmbOfFin_mem _ _

def keepMaxNode {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) (child : Fin (n+1)→TurnTree A) : TurnTree A :=
  .maxChoice (s.card-1) (fun i => child (retainedIndex s hs i))

def keepMinNode {n : ℕ} (s : Finset (Fin (n+1))) (hs : s.Nonempty) (child : Fin (n+1)→TurnTree A) : TurnTree A :=
  .minChoice (s.card-1) (fun i => child (retainedIndex s hs i))

def orderedRetained (f : A→ℝ) : TurnTree A→TurnTree A
  | .leaf l => .leaf l
  | .maxChoice _ child => keepMaxNode (maxOptimalSet f child) (maxOptimalSet_nonempty f child) (fun i => orderedRetained f (child i))
  | .minChoice _ child => keepMinNode (minOptimalSet f child) (minOptimalSet_nonempty f child) (fun i => orderedRetained f (child i))
  | .chance n prob hp mass child => .chance n prob hp mass (fun i => orderedRetained f (child i))

theorem orderedRetained_value (tree : TurnTree A) (f : A→ℝ) : (tree.orderedRetained f).value f=tree.value f := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    change finiteMax (fun i => (orderedRetained f (child (retainedIndex (maxOptimalSet f child) (maxOptimalSet_nonempty f child) i))).value f)=
      finiteMax (fun j => (child j).value f)
    simp only [ih]
    have h (i : Fin ((maxOptimalSet f child).card-1+1)) :
        (child (retainedIndex (maxOptimalSet f child) (maxOptimalSet_nonempty f child) i)).value f=finiteMax (fun j => (child j).value f) :=
      (Finset.mem_filter.mp (retainedIndex_mem _ _ i)).2
    simp only [h,finiteMax_const]
  | minChoice n child ih =>
    change finiteMin (fun i => (orderedRetained f (child (retainedIndex (minOptimalSet f child) (minOptimalSet_nonempty f child) i))).value f)=
      finiteMin (fun j => (child j).value f)
    simp only [ih]
    have h (i : Fin ((minOptimalSet f child).card-1+1)) :
        (child (retainedIndex (minOptimalSet f child) (minOptimalSet_nonempty f child) i)).value f=finiteMin (fun j => (child j).value f) :=
      (Finset.mem_filter.mp (retainedIndex_mem _ _ i)).2
    simp only [h,finiteMin_const]
  | chance n w hw mass child ih => simp only [orderedRetained,value,ih]

theorem orderedRetained_scale (tree : TurnTree A) (f : A→ℝ) {s : ℝ} (hs : 0<s) :
    tree.orderedRetained (fun l => s*f l)=tree.orderedRetained f := by
  have hval (t : TurnTree A) : t.value (fun l => s*f l)=s*t.value f := by
    simpa using t.value_affine f s 0 hs.le
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    have he : maxOptimalSet (fun l => s*f l) child=maxOptimalSet f child := by
      ext i
      simp only [maxOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,hval]
      have hh : finiteMax (fun j => s*(child j).value f)=s*finiteMax (fun j => (child j).value f) := by
        simpa using finiteMax_affine s 0 hs.le (fun j => (child j).value f)
      rw [hh]
      exact ⟨fun he => mul_left_cancel₀ hs.ne' he,fun he => congrArg (s*·) he⟩
    simp only [orderedRetained,ih]
    congr 1
  | minChoice n child ih =>
    have he : minOptimalSet (fun l => s*f l) child=minOptimalSet f child := by
      ext i
      simp only [minOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,hval]
      have hh : finiteMin (fun j => s*(child j).value f)=s*finiteMin (fun j => (child j).value f) := by
        simpa using finiteMin_affine s 0 hs.le (fun j => (child j).value f)
      rw [hh]
      exact ⟨fun he => mul_left_cancel₀ hs.ne' he,fun he => congrArg (s*·) he⟩
    simp only [orderedRetained,ih]
    congr 1
  | chance n w hw mass child ih => simp only [orderedRetained,ih]

end TurnTree
end
end FiniteRange.Games
