import FiniteRange.Games.TiePruning
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.BigOperators

/-! O4: the finite pure-tilt linear forms at every subtree. A maximizing
or minimizing choice selects a child form; a chance node takes the
specified weighted sum of child forms. -/

open scoped RealInnerProductSpace Classical

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def pureForms (q : A→E) : TurnTree A→Finset E
  | .leaf l => {q l}
  | .maxChoice _ child => Finset.univ.biUnion (fun i => pureForms q (child i))
  | .minChoice _ child => Finset.univ.biUnion (fun i => pureForms q (child i))
  | .chance _ w _ _ child => (Fintype.piFinset (fun i => pureForms q (child i))).image
      (fun f => ∑ i,w i • f i)

def subtreeForms (q : A→E) : TurnTree A→Finset E
  | .leaf l => {q l}
  | .maxChoice n child => pureForms q (.maxChoice n child)∪Finset.univ.biUnion (fun i => subtreeForms q (child i))
  | .minChoice n child => pureForms q (.minChoice n child)∪Finset.univ.biUnion (fun i => subtreeForms q (child i))
  | .chance n w hw mass child => pureForms q (.chance n w hw mass child)∪Finset.univ.biUnion (fun i => subtreeForms q (child i))

def selectedForm (q : A→E) (p : E) : TurnTree A→E
  | .leaf l => q l
  | .maxChoice _ child => selectedForm q p (child (argmax (fun i => (child i).value (fun l => ⟪p,q l⟫))))
  | .minChoice _ child => selectedForm q p (child (argmin (fun i => (child i).value (fun l => ⟪p,q l⟫))))
  | .chance _ w _ _ child => ∑ i,w i • selectedForm q p (child i)

theorem selectedForm_value (tree : TurnTree A) (q : A→E) (p : E) :
    tree.value (fun l => ⟪p,q l⟫)=⟪p,tree.selectedForm q p⟫ := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih => exact ih (argmax (fun i => (child i).value (fun l => ⟪p,q l⟫)))
  | minChoice n child ih => exact ih (argmin (fun i => (child i).value (fun l => ⟪p,q l⟫)))
  | chance n w hw mass child ih =>
    simp only [value,selectedForm,inner_sum,real_inner_smul_right,ih]

theorem selectedForm_mem (tree : TurnTree A) (q : A→E) (p : E) : tree.selectedForm q p∈tree.pureForms q := by
  classical
  induction tree with
  | leaf l => simp [selectedForm,pureForms]
  | maxChoice n child ih =>
    apply Finset.mem_biUnion.mpr
    exact ⟨argmax (fun i => (child i).value (fun l => ⟪p,q l⟫)),Finset.mem_univ _,ih _⟩
  | minChoice n child ih =>
    apply Finset.mem_biUnion.mpr
    exact ⟨argmin (fun i => (child i).value (fun l => ⟪p,q l⟫)),Finset.mem_univ _,ih _⟩
  | chance n w hw mass child ih =>
    apply Finset.mem_image.mpr
    exact ⟨fun i => (child i).selectedForm q p,Fintype.mem_piFinset.mpr ih,rfl⟩

theorem pureForms_subset_subtreeForms (tree : TurnTree A) (q : A→E) : tree.pureForms q⊆tree.subtreeForms q := by
  classical
  cases tree <;> simp [pureForms,subtreeForms]

/-- If the weak order of all subtree forms is identical at two tilts,
the form selected at the first tilt also represents the second value.
This holds even when some maximizing or minimizing choices remain tied. -/
theorem form_order_preserves_value (tree : TurnTree A) (q : A→E) (p w : E)
    (hord : ∀ a∈tree.subtreeForms q, ∀ b∈tree.subtreeForms q, (⟪p,a⟫≤⟪p,b⟫ ↔ ⟪w,a⟫≤⟪w,b⟫)) :
    tree.value (fun l => ⟪w,q l⟫)=⟪w,tree.selectedForm q p⟫ := by
  classical
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    have hsub (i : Fin (n+1)) : (child i).subtreeForms q⊆(TurnTree.maxChoice n child).subtreeForms q := by
      intro a ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
    have hv (i : Fin (n+1)) := ih i (fun a ha b hb => hord a (hsub i ha) b (hsub i hb))
    let i₀ := argmax (fun i => (child i).value (fun l => ⟪p,q l⟫))
    have hmax (i : Fin (n+1)) : ⟪w,(child i).selectedForm q p⟫≤⟪w,(child i₀).selectedForm q p⟫ := by
      apply (hord _ (hsub i ((child i).pureForms_subset_subtreeForms q ((child i).selectedForm_mem q p)))
        _ (hsub i₀ ((child i₀).pureForms_subset_subtreeForms q ((child i₀).selectedForm_mem q p)))).mp
      rw [← (child i).selectedForm_value q p,← (child i₀).selectedForm_value q p]
      change (child i).value (fun l => ⟪p,q l⟫)≤finiteMax (fun j => (child j).value (fun l => ⟪p,q l⟫))
      exact le_finiteMax (fun j => (child j).value (fun l => ⟪p,q l⟫)) i
    change finiteMax (fun i => (child i).value (fun l => ⟪w,q l⟫))=⟪w,(child i₀).selectedForm q p⟫
    simp only [hv]
    exact le_antisymm (finiteMax_le _ _ hmax) (le_finiteMax (fun i => ⟪w,(child i).selectedForm q p⟫) i₀)
  | minChoice n child ih =>
    have hsub (i : Fin (n+1)) : (child i).subtreeForms q⊆(TurnTree.minChoice n child).subtreeForms q := by
      intro a ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
    have hv (i : Fin (n+1)) := ih i (fun a ha b hb => hord a (hsub i ha) b (hsub i hb))
    let i₀ := argmin (fun i => (child i).value (fun l => ⟪p,q l⟫))
    have hmin (i : Fin (n+1)) : ⟪w,(child i₀).selectedForm q p⟫≤⟪w,(child i).selectedForm q p⟫ := by
      apply (hord _ (hsub i₀ ((child i₀).pureForms_subset_subtreeForms q ((child i₀).selectedForm_mem q p)))
        _ (hsub i ((child i).pureForms_subset_subtreeForms q ((child i).selectedForm_mem q p)))).mp
      rw [← (child i).selectedForm_value q p,← (child i₀).selectedForm_value q p]
      change finiteMin (fun j => (child j).value (fun l => ⟪p,q l⟫))≤(child i).value (fun l => ⟪p,q l⟫)
      exact finiteMin_le (fun j => (child j).value (fun l => ⟪p,q l⟫)) i
    change finiteMin (fun i => (child i).value (fun l => ⟪w,q l⟫))=⟪w,(child i₀).selectedForm q p⟫
    simp only [hv]
    exact le_antisymm (finiteMin_le (fun i => ⟪w,(child i).selectedForm q p⟫) i₀) (le_finiteMin _ _ hmin)
  | chance n prob hp mass child ih =>
    have hsub (i : Fin (n+1)) : (child i).subtreeForms q⊆(TurnTree.chance n prob hp mass child).subtreeForms q := by
      intro a ha
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)
    have hv (i : Fin (n+1)) := ih i (fun a ha b hb => hord a (hsub i ha) b (hsub i hb))
    simp only [value,selectedForm,inner_sum,real_inner_smul_right,hv]

end TurnTree
end
end FiniteRange.Games
