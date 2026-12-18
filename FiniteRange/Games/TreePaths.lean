import FiniteRange.Games.TreeBind
import FiniteRange.Games.Tilt

/-! Actual paths in a fixed finite observed block have exactly its
length, bounded displacement, and the additive sum of leaf payments. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A B X : Type*} [AddCommGroup X]

def AllLeaves (P : A→Prop) : TurnTree A→Prop
  | .leaf a => P a
  | .maxChoice _ child => ∀ i, AllLeaves P (child i)
  | .minChoice _ child => ∀ i, AllLeaves P (child i)
  | .chance _ _ _ _ child => ∀ i, AllLeaves P (child i)

theorem allLeaves_bind (tree : TurnTree A) (f : A→TurnTree B) (P : B→Prop) :
    (tree.bind f).AllLeaves P ↔ tree.AllLeaves (fun a => (f a).AllLeaves P) := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih => simp only [bind,AllLeaves,ih]
  | minChoice n child ih => simp only [bind,AllLeaves,ih]
  | chance n w hw mass child ih => simp only [bind,AllLeaves,ih]

theorem allLeaves_map (tree : TurnTree A) (f : A→B) (P : B→Prop) :
    (tree.map f).AllLeaves P ↔ tree.AllLeaves (fun a => P (f a)) := tree.allLeaves_bind (fun a => .leaf (f a)) P

theorem allLeaves_true (tree : TurnTree A) (P : A→Prop) (h : ∀ a, P a) : tree.AllLeaves P := by
  induction tree with
  | leaf a => exact h a
  | maxChoice n child ih => exact ih
  | minChoice n child ih => exact ih
  | chance n w hw mass child ih => exact ih

theorem allLeaves_imp (tree : TurnTree A) {P Q : A→Prop} (h : tree.AllLeaves P) (himp : ∀ a, P a→Q a) : tree.AllLeaves Q := by
  induction tree with
  | leaf a => exact himp a h
  | maxChoice n child ih => exact fun i => ih i (h i)
  | minChoice n child ih => exact fun i => ih i (h i)
  | chance n w hw mass child ih => exact fun i => ih i (h i)

theorem pathTree_length (tree : TurnTree A) (n : ℕ) : (tree.pathTree n).AllLeaves (fun path => path.length=n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pathTree,allLeaves_bind]
    apply tree.allLeaves_true
    intro a
    rw [allLeaves_map]
    exact (tree.pathTree n).allLeaves_imp ih (fun path h => by simp [h])

theorem value_congr_allLeaves (tree : TurnTree A) (f g : A→ℝ) (h : tree.AllLeaves (fun a => f a=g a)) :
    tree.value f=tree.value g := by
  induction tree with
  | leaf a => exact h
  | maxChoice n child ih => simp only [value,fun i => ih i (h i)]
  | minChoice n child ih => simp only [value,fun i => ih i (h i)]
  | chance n w hw mass child ih => simp only [value,fun i => ih i (h i)]

theorem pathPay_add (q : A→X) (g : X→A→ℝ) (f : A→ℝ) (x : X) (w : List A) :
    pathPay q (fun x a => g x a+f a) x w=pathPay q g x w+(w.map f).sum := by
  induction w generalizing x with
  | nil => simp [pathPay]
  | cons a w ih => simp only [pathPay,List.map_cons,List.sum_cons,ih]; ring

theorem pathPay_bound (q : A→X) (g : X→A→ℝ) {M : ℝ} (hM : 0≤M) (h : ∀ x l, |g x l|≤M)
    (x : X) (w : List A) : |pathPay q g x w|≤M*w.length := by
  induction w generalizing x with
  | nil => simp [pathPay]
  | cons a w ih =>
    simp only [pathPay,List.length_cons]
    exact (abs_add_le _ _).trans (by push_cast; linarith only [h x a,ih (x+q a)])

theorem pathEnd_add (q : A→X) (x z : X) (w : List A) : pathEnd q (x+z) w=pathEnd q x w+z := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [pathEnd]
    rw [show x+z+q a=x+q a+z by abel,ih]

theorem pathEnd_height (q : A→X) (height : X→+ℝ) (x : X) (w : List A) :
    height (pathEnd q x w)-height x=(w.map fun a => height (q a)).sum := by
  induction w generalizing x with
  | nil => simp [pathEnd]
  | cons a w ih =>
    simp only [pathEnd,List.map_cons,List.sum_cons]
    have hh := ih (x+q a)
    rw [map_add] at hh
    linarith only [hh]

theorem pathEnd_dist {d : ℕ} (q : A→Site d) {D : ℝ} (hD : 0≤D) (hm : ∀ l, ‖embed (q l)‖≤D)
    (x : Site d) (w : List A) : dist (embed (pathEnd q x w)) (embed x)≤D*w.length := by
  induction w generalizing x with
  | nil => simp [pathEnd]
  | cons a w ih =>
    simp only [pathEnd,List.length_cons]
    have ht := dist_triangle (embed (pathEnd q (x+q a) w)) (embed (x+q a)) (embed x)
    have hstep : dist (embed (x+q a)) (embed x)≤D := by
      rw [embed_add,dist_eq_norm,add_sub_cancel_left]
      exact hm a
    push_cast
    linarith only [ht,hstep,ih (x+q a)]

end TurnTree
end
end FiniteRange.Games
