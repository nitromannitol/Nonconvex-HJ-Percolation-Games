import FiniteRange.Games.TreeTotal

/-! O4: retain every pure-tilt optimal decision at an observed node.
Chance nodes preserve their full set of branches and probabilities. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

def maxOptimalChild (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :=
  {i : Fin (n+1) // (child i).value f=finiteMax (fun j => (child j).value f)}

def minOptimalChild (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :=
  {i : Fin (n+1) // (child i).value f=finiteMin (fun j => (child j).value f)}

instance maxOptimalChild_fintype (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :
    Fintype (maxOptimalChild f n child) := by
  classical
  unfold maxOptimalChild
  infer_instance

instance minOptimalChild_fintype (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :
    Fintype (minOptimalChild f n child) := by
  classical
  unfold minOptimalChild
  infer_instance

instance maxOptimalChild_nonempty (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :
    Nonempty (maxOptimalChild f n child) := ⟨⟨argmax (fun j => (child j).value f),rfl⟩⟩

instance minOptimalChild_nonempty (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :
    Nonempty (minOptimalChild f n child) := ⟨⟨argmin (fun j => (child j).value f),rfl⟩⟩

def maxRetainedIndex (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :
    Fin (Fintype.card (maxOptimalChild f n child)-1+1) ≃ maxOptimalChild f n child :=
  (finCongr (by have h := Fintype.card_pos (α := maxOptimalChild f n child); omega)).trans (Fintype.equivFin _).symm

def minRetainedIndex (f : A→ℝ) (n : ℕ) (child : Fin (n+1)→TurnTree A) :
    Fin (Fintype.card (minOptimalChild f n child)-1+1) ≃ minOptimalChild f n child :=
  (finCongr (by have h := Fintype.card_pos (α := minOptimalChild f n child); omega)).trans (Fintype.equivFin _).symm

/-- All optimal children are retained, with the original observed tree
below each selected child. No tie is broken. -/
def retainedTree (f : A→ℝ) : TurnTree A→TurnTree A
  | .leaf l => .leaf l
  | .maxChoice n child => .maxChoice (Fintype.card (maxOptimalChild f n child)-1)
      (fun i => retainedTree f (child (maxRetainedIndex f n child i).val))
  | .minChoice n child => .minChoice (Fintype.card (minOptimalChild f n child)-1)
      (fun i => retainedTree f (child (minRetainedIndex f n child i).val))
  | .chance n w hw mass child => .chance n w hw mass (fun i => retainedTree f (child i))

theorem retainedTree_pure_value (f : A→ℝ) (tree : TurnTree A) : (tree.retainedTree f).value f=tree.value f := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih =>
    change finiteMax (fun i => (retainedTree f (child (maxRetainedIndex f n child i).val)).value f)=
      finiteMax (fun j => (child j).value f)
    simp only [ih]
    have h (i : Fin (Fintype.card (maxOptimalChild f n child)-1+1)) :
        (child (maxRetainedIndex f n child i).val).value f=finiteMax (fun j => (child j).value f) :=
      (maxRetainedIndex f n child i).property
    simp only [h,finiteMax_const]
  | minChoice n child ih =>
    change finiteMin (fun i => (retainedTree f (child (minRetainedIndex f n child i).val)).value f)=
      finiteMin (fun j => (child j).value f)
    simp only [ih]
    have h (i : Fin (Fintype.card (minOptimalChild f n child)-1+1)) :
        (child (minRetainedIndex f n child i).val).value f=finiteMin (fun j => (child j).value f) :=
      (minRetainedIndex f n child i).property
    simp only [h,finiteMin_const]
  | chance n w hw mass child ih => simp only [retainedTree,value,ih]

end TurnTree
end
end FiniteRange.Games
