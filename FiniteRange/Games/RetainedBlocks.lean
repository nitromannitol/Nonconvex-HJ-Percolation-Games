import FiniteRange.Games.TreeBind
import FiniteRange.Games.CanonicalRetained
import FiniteRange.Games.TiePenalty

/-! O4: fixed-length full-turn blocks are themselves observed trees.
Their retained tree is the corresponding block of the retained turn,
and all nonoptimal pure-tilt gaps are inherited from the turn. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A B : Type*}

theorem orderedRetained_add_const (tree : TurnTree A) (f : A→ℝ) (c : ℝ) :
    tree.orderedRetained (fun l => f l+c)=tree.orderedRetained f := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    have he : maxOptimalSet (fun l => f l+c) child=maxOptimalSet f child := by
      ext i
      simp only [maxOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,value_add_const]
      have hh : finiteMax (fun j => (child j).value f+c)=finiteMax (fun j => (child j).value f)+c := by
        simpa using finiteMax_affine 1 c zero_le_one (fun j => (child j).value f)
      rw [hh,add_left_inj]
    simp only [orderedRetained,ih]
    congr 1
  | minChoice n child ih =>
    have he : minOptimalSet (fun l => f l+c) child=minOptimalSet f child := by
      ext i
      simp only [minOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,value_add_const]
      have hh : finiteMin (fun j => (child j).value f+c)=finiteMin (fun j => (child j).value f)+c := by
        simpa using finiteMin_affine 1 c zero_le_one (fun j => (child j).value f)
      rw [hh,add_left_inj]
    simp only [orderedRetained,ih]
    congr 1
  | chance n w hw mass child ih => simp only [orderedRetained,ih]

theorem separatedGaps_add_const (tree : TurnTree A) (f : A→ℝ) (c κ : ℝ) (h : tree.separatedGaps f κ) :
    tree.separatedGaps (fun l => f l+c) κ := by
  induction tree with
  | leaf l => trivial
  | maxChoice n child ih =>
    refine ⟨fun i => ?_,fun i => ih i (h.2 i)⟩
    rw [value_add_const,value_add_const,add_sub_add_right_eq_sub]
    exact h.1 i
  | minChoice n child ih =>
    refine ⟨fun i => ?_,fun i => ih i (h.2 i)⟩
    rw [value_add_const,value_add_const,add_sub_add_right_eq_sub]
    exact h.1 i
  | chance n w hw mass child ih => exact fun i => ih i (h i)

theorem orderedRetained_bind (tree : TurnTree A) (next : A→TurnTree B) (f : B→ℝ) :
    (tree.bind next).orderedRetained f=
      (tree.orderedRetained (fun a => (next a).value f)).bind (fun a => (next a).orderedRetained f) := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    have he : maxOptimalSet f (fun i => (child i).bind next)=maxOptimalSet (fun a => (next a).value f) child := by
      ext i
      simp only [maxOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,value_bind]
    simp only [bind,orderedRetained,ih]
    rw [show keepMaxNode (maxOptimalSet f (fun i => (child i).bind next)) (maxOptimalSet_nonempty f _) _=
      keepMaxNode (maxOptimalSet (fun a => (next a).value f) child) (maxOptimalSet_nonempty (fun a => (next a).value f) child) _ by congr 1]
    rfl
  | minChoice n child ih =>
    have he : minOptimalSet f (fun i => (child i).bind next)=minOptimalSet (fun a => (next a).value f) child := by
      ext i
      simp only [minOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,value_bind]
    simp only [bind,orderedRetained,ih]
    rw [show keepMinNode (minOptimalSet f (fun i => (child i).bind next)) (minOptimalSet_nonempty f _) _=
      keepMinNode (minOptimalSet (fun a => (next a).value f) child) (minOptimalSet_nonempty (fun a => (next a).value f) child) _ by congr 1]
    rfl
  | chance n w hw mass child ih => simp only [bind,orderedRetained,ih]

theorem orderedRetained_map (tree : TurnTree A) (g : A→B) (f : B→ℝ) :
    (tree.map g).orderedRetained f=(tree.orderedRetained (f ∘ g)).map g := by
  rw [map,orderedRetained_bind]
  rfl

theorem separatedGaps_bind (tree : TurnTree A) (next : A→TurnTree B) (f : B→ℝ) (κ : ℝ)
    (h : tree.separatedGaps (fun a => (next a).value f) κ)
    (hn : ∀ a, (next a).separatedGaps f κ) : (tree.bind next).separatedGaps f κ := by
  induction tree with
  | leaf l => exact hn l
  | maxChoice n child ih =>
    refine ⟨fun i => ?_,fun i => ih i (h.2 i)⟩
    change ((child i).bind next |> fun t => (TurnTree.maxChoice n (fun j => (child j).bind next)).value f-t.value f)=0 ∨
      κ≤(TurnTree.maxChoice n (fun j => (child j).bind next)).value f-((child i).bind next).value f
    have he := (TurnTree.maxChoice n child).value_bind next f
    simp only [bind] at he
    simpa only [he,value_bind] using h.1 i
  | minChoice n child ih =>
    refine ⟨fun i => ?_,fun i => ih i (h.2 i)⟩
    have he := (TurnTree.minChoice n child).value_bind next f
    simp only [bind] at he
    change ((child i).bind next).value f-(TurnTree.minChoice n (fun j => (child j).bind next)).value f=0 ∨
      κ≤((child i).bind next).value f-(TurnTree.minChoice n (fun j => (child j).bind next)).value f
    simpa only [he,value_bind] using h.1 i
  | chance n w hw mass child ih => exact fun i => ih i (h i)

theorem separatedGaps_map (tree : TurnTree A) (g : A→B) (f : B→ℝ) (κ : ℝ)
    (h : tree.separatedGaps (f ∘ g) κ) : (tree.map g).separatedGaps f κ :=
  tree.separatedGaps_bind (fun a => .leaf (g a)) f κ h (fun _ => trivial)

theorem orderedRetained_pathTree (tree : TurnTree A) (f : A→ℝ) (n : ℕ) :
    (tree.pathTree n).orderedRetained (fun path => (path.map f).sum)=(tree.orderedRetained f).pathTree n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathTree,orderedRetained_bind]
    have hv (a : A) : ((tree.pathTree n).map (List.cons a)).value (fun path => (path.map f).sum)=
        f a+tree.value f*n := by
      rw [value_map]
      have h := (tree.pathTree n).value_add_const (fun path => (path.map f).sum) (f a)
      simp only [Function.comp_def,List.map_cons,List.sum_cons]
      simp_rw [add_comm (f a)]
      rw [h,pathTree_additive]
    simp_rw [hv]
    rw [tree.orderedRetained_add_const]
    change (tree.orderedRetained f).bind (fun a => ((tree.pathTree n).map (List.cons a)).orderedRetained _) =
      (tree.orderedRetained f).bind (fun a => ((tree.orderedRetained f).pathTree n).map (List.cons a))
    congr 1
    funext a
    rw [orderedRetained_map]
    simp only [Function.comp_def,List.map_cons,List.sum_cons]
    simp_rw [add_comm (f a)]
    rw [orderedRetained_add_const,ih]

theorem separatedGaps_pathTree (tree : TurnTree A) (f : A→ℝ) (κ : ℝ) (hgap : tree.separatedGaps f κ) (n : ℕ) :
    (tree.pathTree n).separatedGaps (fun path => (path.map f).sum) κ := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [pathTree]
    apply separatedGaps_bind
    · have hv (a : A) : ((tree.pathTree n).map (List.cons a)).value (fun path => (path.map f).sum)=
          f a+tree.value f*n := by
        rw [value_map]
        have h := (tree.pathTree n).value_add_const (fun path => (path.map f).sum) (f a)
        simp only [Function.comp_def,List.map_cons,List.sum_cons]
        simp_rw [add_comm (f a)]
        rw [h,pathTree_additive]
      simp_rw [hv]
      exact tree.separatedGaps_add_const f _ κ hgap
    · intro a
      apply separatedGaps_map
      simp only [Function.comp_def,List.map_cons,List.sum_cons]
      simp_rw [add_comm (f a)]
      exact (tree.pathTree n).separatedGaps_add_const _ _ κ ih

end TurnTree
end
end FiniteRange.Games
