import FiniteRange.Games.TreeDuality
import FiniteRange.Games.TreePaths

/-! S1/S2: a fixed observed turn tree has the genuine finite expected
truncated hitting-time game. A player's uniform exact-visit guarantee
in this game gives the ordered value comparison for all horizons. -/

open scoped Classical
namespace FiniteRange.Games
noncomputable section
namespace TurnTree

variable {A X : Type*} [AddCommGroup X]

/-- Number of turns before the first visit to y, truncated to the
length of the actual finite turn history. -/
def hittingTurns (q : A→X) (y x : X) : List A→ℕ
  | [] => 0
  | a::w => if x=y then 0 else 1+hittingTurns q y (x+q a) w

def hittingValue (tree : TurnTree A) (q : A→X) (y : X) : ℕ→X→ℝ
  | 0,_=>0
  | n+1,x => if x=y then 0 else 1+tree.value (fun a=>hittingValue tree q y n (x+q a))

theorem hittingValue_pathTree (tree : TurnTree A) (q : A→X) (y x : X) (n : ℕ) :
    tree.hittingValue q y n x=(tree.pathTree n).value (fun w=>(hittingTurns q y x w:ℝ)) := by
  induction n generalizing x with
  | zero => simp [hittingValue,pathTree,value,hittingTurns]
  | succ n ih =>
    rw [hittingValue,pathTree_value]
    by_cases hxy : x=y
    · simp only [if_pos hxy,hittingTurns]
      simp only [Nat.cast_zero,value_const]
    · rw [if_neg hxy]
      have hh (a : A) : (tree.pathTree n).value (fun w=>(hittingTurns q y x (a::w):ℝ))=
          tree.hittingValue q y n (x+q a)+1 := by
        simp only [hittingTurns,if_neg hxy,Nat.cast_add,Nat.cast_one]
        simp_rw [add_comm (1:ℝ)]
        rw [value_add_const,← ih]
      simp_rw [hh]
      rw [value_add_const,add_comm]

theorem hittingValue_nonneg (tree : TurnTree A) (q : A→X) (y x : X) (n : ℕ) :
    0≤tree.hittingValue q y n x := by
  rw [hittingValue_pathTree,← (tree.pathTree n).value_const 0]
  exact (tree.pathTree n).value_mono (fun _=>Nat.cast_nonneg _)

theorem hittingValue_le_of_minPlan (tree : TurnTree A) (q : A→X) (y x : X) (n : ℕ)
    {C : ℝ} (h : ∃ Q : MinTurnPlan (tree.pathTree n), ∀ P : MaxTurnPlan (tree.pathTree n),
      (tree.pathTree n).planValue (fun w=>(hittingTurns q y x w:ℝ)) P Q≤C) :
    tree.hittingValue q y n x≤C := by
  obtain ⟨Q,hQ⟩ := h
  rw [hittingValue_pathTree]
  exact (maxPlan_guarantee _ _ Q).trans (hQ _)

theorem total_age_one_lower (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {M : ℝ}
    (h : ∀ x a, |g x a|≤M) (n : ℕ) (x : X) :
    tree.total q g n x-M≤tree.total q g (n+1) x := by
  induction n generalizing x with
  | zero =>
    simp only [total,sub_zero,zero_sub,add_zero]
    rw [← tree.value_const (-M)]
    exact tree.value_mono (fun a => (abs_le.mp (h x a)).1)
  | succ n ih =>
    rw [sub_eq_add_neg]
    simp only [total]
    rw [← tree.value_add_const]
    apply tree.value_mono
    intro a
    have hh := ih (x+q a)
    change g x a+tree.total q g n (x+q a)+ -M≤g x a+tree.total q g (n+1) (x+q a)
    linarith only [hh]

theorem total_hitting_comparison (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {M : ℝ}
    (hM : 0≤M) (hpay : ∀ x a, |g x a|≤M) (n : ℕ) (x y : X) :
    tree.total q g n x-tree.total q g n y≤2*M*tree.hittingValue q y n x := by
  induction n generalizing x with
  | zero => simp [total,hittingValue]
  | succ n ih =>
    by_cases hxy : x=y
    · subst x
      simp [hittingValue]
    · have hh (a : A) : g x a+tree.total q g n (x+q a)≤
          2*M*tree.hittingValue q y n (x+q a)+(tree.total q g n y+M) := by
        linarith only [(abs_le.mp (hpay x a)).2,ih (x+q a)]
      have hu := tree.value_mono hh
      rw [tree.value_affine _ _ _ (by positivity)] at hu
      have hl := tree.total_age_one_lower q g hpay n y
      change tree.total q g (n+1) x≤2*M*tree.value (fun a => tree.hittingValue q y n (x+q a))+(tree.total q g n y+M) at hu
      rw [hittingValue,if_neg hxy]
      linarith only [hu,hl]

theorem dual_bind {B : Type*} (tree : TurnTree A) (f : A→TurnTree B) :
    (tree.bind f).dual=tree.dual.bind (fun a=>(f a).dual) := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih => simp only [bind,dual,ih]
  | minChoice n child ih => simp only [bind,dual,ih]
  | chance n w hp mass child ih => simp only [bind,dual,ih]

theorem dual_map {B : Type*} (tree : TurnTree A) (f : A→B) : (tree.map f).dual=tree.dual.map f :=
  tree.dual_bind (fun a=>.leaf (f a))

theorem dual_pathTree (tree : TurnTree A) (n : ℕ) : (tree.pathTree n).dual=tree.dual.pathTree n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pathTree,dual_bind,dual_map,ih]

theorem dual_hittingValue_le_of_maxPlan (tree : TurnTree A) (q : A→X) (y x : X) (n : ℕ)
    {C : ℝ} (h : ∃ P : MaxTurnPlan (tree.pathTree n), ∀ Q : MinTurnPlan (tree.pathTree n),
      (tree.pathTree n).planValue (fun w=>(hittingTurns q y x w:ℝ)) P Q≤C) :
    tree.dual.hittingValue q y n x≤C := by
  obtain ⟨P,hP⟩ := h
  let f := fun w : List A => -(hittingTurns q y x w:ℝ)
  let T := tree.pathTree n
  let Q := T.minPlan f
  have hneg : T.planValue f P Q= -(T.planValue (fun w=>(hittingTurns q y x w:ℝ)) P Q) := by
    simpa [f] using T.planValue_affine P Q (fun w=>(hittingTurns q y x w:ℝ)) (-1) 0
  have hh := T.minPlan_guarantee f P
  have hb := hP Q
  change T.planValue f P Q≤T.value f at hh
  rw [hittingValue_pathTree,← dual_pathTree]
  have he := T.dual_value_neg f
  simp only [f,neg_neg] at he
  rw [he]
  linarith only [hh,hb,hneg]

/-- A fixed player can force every finite truncation of a visit
with the same expected cost bound. An infinite observed policy with
that expected visit time provides these finite contingent plans. -/
def MinTreeVisit (tree : TurnTree A) (q : A→X) (x y : X) (C : ℝ) : Prop :=
  ∀ n : ℕ, ∃ Q : MinTurnPlan (tree.pathTree n), ∀ P : MaxTurnPlan (tree.pathTree n),
    (tree.pathTree n).planValue (fun w=>(hittingTurns q y x w:ℝ)) P Q≤C

def MaxTreeVisit (tree : TurnTree A) (q : A→X) (x y : X) (C : ℝ) : Prop :=
  ∀ n : ℕ, ∃ P : MaxTurnPlan (tree.pathTree n), ∀ Q : MinTurnPlan (tree.pathTree n),
    (tree.pathTree n).planValue (fun w=>(hittingTurns q y x w:ℝ)) P Q≤C

theorem MinTreeVisit.total_comparison {tree : TurnTree A} {q : A→X} {x y : X} {C : ℝ}
    (h : tree.MinTreeVisit q x y C) (g : X→A→ℝ) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x a, |g x a|≤M) (n : ℕ) :
    tree.total q g n x-tree.total q g n y≤2*M*C :=
  (tree.total_hitting_comparison q g hM hpay n x y).trans
    (mul_le_mul_of_nonneg_left (tree.hittingValue_le_of_minPlan q y x n (h n)) (by positivity))

theorem MaxTreeVisit.total_comparison {tree : TurnTree A} {q : A→X} {x y : X} {C : ℝ}
    (h : tree.MaxTreeVisit q x y C) (g : X→A→ℝ) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x a, |g x a|≤M) (n : ℕ) :
    tree.total q g n y-tree.total q g n x≤2*M*C := by
  have h₁ := tree.dual.total_hitting_comparison q (fun x a=> -g x a) hM
    (fun x a=>by simpa using hpay x a) n x y
  have h₂ := tree.dual_hittingValue_le_of_maxPlan q y x n (h n)
  rw [tree.dual_total_neg,tree.dual_total_neg,neg_sub_neg] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

end TurnTree
end
end FiniteRange.Games
