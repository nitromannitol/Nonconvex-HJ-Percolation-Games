import FiniteRange.Games.Bellman
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! S1 extension: a fixed finite tree of observed decisions and public
chance, with a reward and displacement at every leaf. -/

open scoped BigOperators

namespace FiniteRange.Games

noncomputable section

/-- Observed choices have at least one action. Chance probabilities are
fixed, nonnegative, and sum to one; zero-probability branches are allowed. -/
inductive TurnTree (Leaf : Type*)
  | leaf (a : Leaf)
  | maxChoice (n : ℕ) (child : Fin (n+1) → TurnTree Leaf)
  | minChoice (n : ℕ) (child : Fin (n+1) → TurnTree Leaf)
  | chance (n : ℕ) (weight : Fin (n+1) → ℝ)
      (nonnegative : ∀ i, 0 ≤ weight i) (mass : ∑ i, weight i = 1)
      (child : Fin (n+1) → TurnTree Leaf)

namespace TurnTree

variable {Leaf : Type*}

/-- Backward induction over the observed tree, averaging at public chance
nodes. -/
def value (pay : Leaf → ℝ) : TurnTree Leaf → ℝ
  | .leaf a => pay a
  | .maxChoice _ child => finiteMax (fun i => value pay (child i))
  | .minChoice _ child => finiteMin (fun i => value pay (child i))
  | .chance _ w _ _ child => ∑ i, w i * value pay (child i)

theorem value_mono (tree : TurnTree Leaf) {f g : Leaf → ℝ} (h : ∀ a, f a ≤ g a) :
    tree.value f ≤ tree.value g := by
  induction tree with
  | leaf a => exact h a
  | maxChoice n child ih => exact finiteMax_mono ih
  | minChoice n child ih => exact finiteMin_mono ih
  | chance n w hw mass child ih =>
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i))

theorem value_affine (tree : TurnTree Leaf) (f : Leaf → ℝ) (s c : ℝ) (hs : 0 ≤ s) :
    tree.value (fun a => s*f a+c) = s*tree.value f+c := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih =>
    change finiteMax (fun i => (child i).value (fun a => s*f a+c)) =
      s*finiteMax (fun i => (child i).value f)+c
    simp only [ih,finiteMax_affine s c hs]
  | minChoice n child ih =>
    change finiteMin (fun i => (child i).value (fun a => s*f a+c)) =
      s*finiteMin (fun i => (child i).value f)+c
    simp only [ih,finiteMin_affine s c hs]
  | chance n w hw mass child ih =>
    change (∑ i, w i*(child i).value (fun a => s*f a+c)) =
      s*(∑ i, w i*(child i).value f)+c
    simp only [ih]
    calc
      _ = ∑ i, (s*(w i*(child i).value f)+c*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mass,mul_one]

theorem value_add_const (tree : TurnTree Leaf) (f : Leaf → ℝ) (c : ℝ) :
    tree.value (fun a => f a+c) = tree.value f+c := by
  simpa only [one_mul] using tree.value_affine f 1 c zero_le_one

theorem value_abs_sub_le (tree : TurnTree Leaf) {f g : Leaf → ℝ} {C : ℝ}
    (h : ∀ a, |f a-g a| ≤ C) : |tree.value f-tree.value g| ≤ C := by
  have hu : tree.value f ≤ tree.value g+C := by
    rw [← tree.value_add_const]
    apply tree.value_mono
    intro a
    linarith [(abs_le.mp (h a)).2]
  have hl : tree.value g ≤ tree.value f+C := by
    rw [← tree.value_add_const]
    apply tree.value_mono
    intro a
    linarith [(abs_le.mp (h a)).1]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The one-turn tree Bellman operation. -/
def bellman {X : Type*} (tree : TurnTree Leaf) (reward : X → Leaf → ℝ)
    (next : X → Leaf → X) (a b : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  tree.value (fun l => a*reward x l+b*f (next x l))

theorem bellman_mono {X : Type*} (tree : TurnTree Leaf) (reward : X → Leaf → ℝ)
    (next : X → Leaf → X) (a b : ℝ) (hb : 0 ≤ b) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) (x : X) :
    tree.bellman reward next a b f x ≤ tree.bellman reward next a b g x :=
  tree.value_mono (fun l => add_le_add_right (mul_le_mul_of_nonneg_left (h (next x l)) hb) _)

theorem bellman_add_const {X : Type*} (tree : TurnTree Leaf) (reward : X → Leaf → ℝ)
    (next : X → Leaf → X) (a b c : ℝ) (f : X → ℝ) (x : X) :
    tree.bellman reward next a b (fun y => f y+c) x =
      tree.bellman reward next a b f x+b*c := by
  unfold bellman
  rw [← tree.value_add_const]
  congr 1
  funext l
  ring

/-- A pure contingent plan on a single turn tree. Each player chooses at
its own nodes and retains a continuation at every opposing or chance node. -/
inductive MaxTurnPlan : TurnTree Leaf → Type _
  | leaf (a : Leaf) : MaxTurnPlan (.leaf a)
  | maxChoice {n : ℕ} {child : Fin (n+1) → TurnTree Leaf} (i : Fin (n+1))
      (plan : MaxTurnPlan (child i)) : MaxTurnPlan (.maxChoice n child)
  | minChoice {n : ℕ} {child : Fin (n+1) → TurnTree Leaf}
      (plan : ∀ i, MaxTurnPlan (child i)) : MaxTurnPlan (.minChoice n child)
  | chance {n : ℕ} {w : Fin (n+1) → ℝ} {hw mass} {child : Fin (n+1) → TurnTree Leaf}
      (plan : ∀ i, MaxTurnPlan (child i)) : MaxTurnPlan (.chance n w hw mass child)

inductive MinTurnPlan : TurnTree Leaf → Type _
  | leaf (a : Leaf) : MinTurnPlan (.leaf a)
  | maxChoice {n : ℕ} {child : Fin (n+1) → TurnTree Leaf}
      (plan : ∀ i, MinTurnPlan (child i)) : MinTurnPlan (.maxChoice n child)
  | minChoice {n : ℕ} {child : Fin (n+1) → TurnTree Leaf} (i : Fin (n+1))
      (plan : MinTurnPlan (child i)) : MinTurnPlan (.minChoice n child)
  | chance {n : ℕ} {w : Fin (n+1) → ℝ} {hw mass} {child : Fin (n+1) → TurnTree Leaf}
      (plan : ∀ i, MinTurnPlan (child i)) : MinTurnPlan (.chance n w hw mass child)

/-- The actual expected leaf payoff of two contingent plans. -/
def planValue (pay : Leaf → ℝ) : (tree : TurnTree Leaf) →
    MaxTurnPlan tree → MinTurnPlan tree → ℝ
  | .leaf a, _, _ => pay a
  | .maxChoice _ child, .maxChoice i plan, .maxChoice other =>
    planValue pay (child i) plan (other i)
  | .minChoice _ child, .minChoice other, .minChoice i plan =>
    planValue pay (child i) (other i) plan
  | .chance _ w _ _ child, .chance max, .chance min =>
    ∑ i, w i * planValue pay (child i) (max i) (min i)

def maxPlan (pay : Leaf → ℝ) : (tree : TurnTree Leaf) → MaxTurnPlan tree
  | .leaf a => .leaf a
  | .maxChoice _ child =>
    let i := argmax (fun i => (child i).value pay)
    .maxChoice i (maxPlan pay (child i))
  | .minChoice _ child => .minChoice (fun i => maxPlan pay (child i))
  | .chance _ _ _ _ child => .chance (fun i => maxPlan pay (child i))

def minPlan (pay : Leaf → ℝ) : (tree : TurnTree Leaf) → MinTurnPlan tree
  | .leaf a => .leaf a
  | .maxChoice _ child => .maxChoice (fun i => minPlan pay (child i))
  | .minChoice _ child =>
    let i := argmin (fun i => (child i).value pay)
    .minChoice i (minPlan pay (child i))
  | .chance _ _ _ _ child => .chance (fun i => minPlan pay (child i))

theorem maxPlan_guarantee (pay : Leaf → ℝ) (tree : TurnTree Leaf) (opponent : MinTurnPlan tree) :
    tree.value pay ≤ tree.planValue pay (tree.maxPlan pay) opponent := by
  induction tree with
  | leaf a => cases opponent; rfl
  | maxChoice n child ih =>
    cases opponent with
    | maxChoice other => exact ih _ (other _)
  | minChoice n child ih =>
    cases opponent with
    | minChoice i plan =>
      exact (finiteMin_le (fun i => (child i).value pay) i).trans (ih i plan)
  | chance n w hw mass child ih =>
    cases opponent with
    | chance other =>
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i (other i)) (hw i))

theorem minPlan_guarantee (pay : Leaf → ℝ) (tree : TurnTree Leaf) (opponent : MaxTurnPlan tree) :
    tree.planValue pay opponent (tree.minPlan pay) ≤ tree.value pay := by
  induction tree with
  | leaf a => cases opponent; rfl
  | maxChoice n child ih =>
    cases opponent with
    | maxChoice i plan =>
      exact (ih i plan).trans (le_finiteMax (fun i => (child i).value pay) i)
  | minChoice n child ih =>
    cases opponent with
    | minChoice other => exact ih _ (other _)
  | chance n w hw mass child ih =>
    cases opponent with
    | chance other =>
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i (other i)) (hw i))

end TurnTree
end
end FiniteRange.Games
