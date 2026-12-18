import FiniteRange.Games.CanonicalRetained
import FiniteRange.Games.TiePenalty

/-! O4: a stable weak order of the finite subtree forms fixes the
whole canonically retained tree. Large positive form gaps give large
loss at every discarded decision. -/

open scoped Classical RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem subtreeForm_mem_parent_max (q : A→E) {n : ℕ} (child : Fin (n+1)→TurnTree A) (i : Fin (n+1)) :
    (child i).subtreeForms q⊆(TurnTree.maxChoice n child).subtreeForms q := by
  intro a ha
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

theorem subtreeForm_mem_parent_min (q : A→E) {n : ℕ} (child : Fin (n+1)→TurnTree A) (i : Fin (n+1)) :
    (child i).subtreeForms q⊆(TurnTree.minChoice n child).subtreeForms q := by
  intro a ha
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

theorem subtreeForm_mem_parent_chance (q : A→E) {n : ℕ} (w : Fin (n+1)→ℝ) (hw : ∀ i, 0≤w i)
    (hm : ∑ i,w i=1) (child : Fin (n+1)→TurnTree A) (i : Fin (n+1)) :
    (child i).subtreeForms q⊆(TurnTree.chance n w hw hm child).subtreeForms q := by
  intro a ha
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩)

theorem selectedForm_mem_subtree (tree : TurnTree A) (q : A→E) (p : E) : tree.selectedForm q p∈tree.subtreeForms q :=
  tree.pureForms_subset_subtreeForms q (tree.selectedForm_mem q p)

theorem orderedRetained_form_order (tree : TurnTree A) (q : A→E) (p w : E)
    (hord : ∀ a∈tree.subtreeForms q, ∀ b∈tree.subtreeForms q, (⟪p,a⟫≤⟪p,b⟫ ↔ ⟪w,a⟫≤⟪w,b⟫)) :
    tree.orderedRetained (fun l => ⟪p,q l⟫)=tree.orderedRetained (fun l => ⟪w,q l⟫) := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    let root := TurnTree.maxChoice n child
    have hsub (i : Fin (n+1)) := subtreeForm_mem_parent_max q child i
    have hc (i : Fin (n+1)) := fun a ha b hb => hord a (hsub i ha) b (hsub i hb)
    have hp : root.value (fun l => ⟪p,q l⟫)=⟪p,root.selectedForm q p⟫ := root.selectedForm_value q p
    have hw := root.form_order_preserves_value q p w hord
    have hset : maxOptimalSet (fun l => ⟪p,q l⟫) child=maxOptimalSet (fun l => ⟪w,q l⟫) child := by
      ext i
      simp only [maxOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and]
      change (child i).value (fun l => ⟪p,q l⟫)=root.value (fun l => ⟪p,q l⟫) ↔
        (child i).value (fun l => ⟪w,q l⟫)=root.value (fun l => ⟪w,q l⟫)
      rw [hp,hw,(child i).selectedForm_value q p,(child i).form_order_preserves_value q p w (hc i)]
      have h₁ := hord _ (hsub i ((child i).selectedForm_mem_subtree q p)) _ (root.selectedForm_mem_subtree q p)
      have h₂ := hord _ (root.selectedForm_mem_subtree q p) _ (hsub i ((child i).selectedForm_mem_subtree q p))
      exact ⟨fun h => le_antisymm (h₁.mp h.le) (h₂.mp h.ge),fun h => le_antisymm (h₁.mpr h.le) (h₂.mpr h.ge)⟩
    simp only [orderedRetained,fun i => ih i (hc i)]
    congr 1 <;> exact hset
  | minChoice n child ih =>
    let root := TurnTree.minChoice n child
    have hsub (i : Fin (n+1)) := subtreeForm_mem_parent_min q child i
    have hc (i : Fin (n+1)) := fun a ha b hb => hord a (hsub i ha) b (hsub i hb)
    have hp : root.value (fun l => ⟪p,q l⟫)=⟪p,root.selectedForm q p⟫ := root.selectedForm_value q p
    have hw := root.form_order_preserves_value q p w hord
    have hset : minOptimalSet (fun l => ⟪p,q l⟫) child=minOptimalSet (fun l => ⟪w,q l⟫) child := by
      ext i
      simp only [minOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and]
      change (child i).value (fun l => ⟪p,q l⟫)=root.value (fun l => ⟪p,q l⟫) ↔
        (child i).value (fun l => ⟪w,q l⟫)=root.value (fun l => ⟪w,q l⟫)
      rw [hp,hw,(child i).selectedForm_value q p,(child i).form_order_preserves_value q p w (hc i)]
      have h₁ := hord _ (hsub i ((child i).selectedForm_mem_subtree q p)) _ (root.selectedForm_mem_subtree q p)
      have h₂ := hord _ (root.selectedForm_mem_subtree q p) _ (hsub i ((child i).selectedForm_mem_subtree q p))
      exact ⟨fun h => le_antisymm (h₁.mp h.le) (h₂.mp h.ge),fun h => le_antisymm (h₁.mpr h.le) (h₂.mpr h.ge)⟩
    simp only [orderedRetained,fun i => ih i (hc i)]
    congr 1 <;> exact hset
  | chance n prob hp mass child ih =>
    have hsub (i : Fin (n+1)) := subtreeForm_mem_parent_chance q prob hp mass child i
    simp only [orderedRetained,fun i => ih i (fun a ha b hb => hord a (hsub i ha) b (hsub i hb))]

theorem separatedGaps_of_form_gaps (tree : TurnTree A) (q : A→E) (p : E) (κ : ℝ)
    (hgap : ∀ a∈tree.subtreeForms q, ∀ b∈tree.subtreeForms q,
      0<⟪p,a-b⟫ → κ≤⟪p,a-b⟫) : tree.separatedGaps (fun l => ⟪p,q l⟫) κ := by
  induction tree with
  | leaf l => trivial
  | maxChoice n child ih =>
    let root := TurnTree.maxChoice n child
    have hsub (i : Fin (n+1)) := subtreeForm_mem_parent_max q child i
    refine ⟨fun i => ?_,fun i => ih i (fun a ha b hb => hgap a (hsub i ha) b (hsub i hb))⟩
    have hn : 0≤root.value (fun l => ⟪p,q l⟫)-(child i).value (fun l => ⟪p,q l⟫) :=
      sub_nonneg.mpr (le_finiteMax (fun j => (child j).value (fun l => ⟪p,q l⟫)) i)
    rcases eq_or_lt_of_le hn with h|h
    · exact Or.inl h.symm
    · right
      change κ≤root.value (fun l => ⟪p,q l⟫)-(child i).value (fun l => ⟪p,q l⟫)
      rw [root.selectedForm_value q p,(child i).selectedForm_value q p] at h ⊢
      have hh := hgap _ (root.selectedForm_mem_subtree q p) _
        (hsub i ((child i).selectedForm_mem_subtree q p)) (by simpa only [inner_sub_right] using h)
      simpa only [inner_sub_right] using hh
  | minChoice n child ih =>
    let root := TurnTree.minChoice n child
    have hsub (i : Fin (n+1)) := subtreeForm_mem_parent_min q child i
    refine ⟨fun i => ?_,fun i => ih i (fun a ha b hb => hgap a (hsub i ha) b (hsub i hb))⟩
    have hn : 0≤(child i).value (fun l => ⟪p,q l⟫)-root.value (fun l => ⟪p,q l⟫) :=
      sub_nonneg.mpr (finiteMin_le (fun j => (child j).value (fun l => ⟪p,q l⟫)) i)
    rcases eq_or_lt_of_le hn with h|h
    · exact Or.inl h.symm
    · right
      change κ≤(child i).value (fun l => ⟪p,q l⟫)-root.value (fun l => ⟪p,q l⟫)
      rw [root.selectedForm_value q p,(child i).selectedForm_value q p] at h ⊢
      have hh := hgap _ (hsub i ((child i).selectedForm_mem_subtree q p)) _
        (root.selectedForm_mem_subtree q p) (by simpa only [inner_sub_right] using h)
      simpa only [inner_sub_right] using hh
  | chance n prob hp mass child ih =>
    intro i
    have hsub := subtreeForm_mem_parent_chance q prob hp mass child i
    exact ih i (fun a ha b hb => hgap a (hsub ha) b (hsub hb))

end TurnTree
end
end FiniteRange.Games
