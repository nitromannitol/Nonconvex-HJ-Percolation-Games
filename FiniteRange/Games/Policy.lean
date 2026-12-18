import FiniteRange.Games.Steering

/-! S1–S2: infinite observed-history policies and the actual visiting-time
hypothesis. Every finite plan is the truncation of an infinite policy.
-/

namespace FiniteRange.Games

noncomputable section

abbrev ObservedTurn (I J : Type*) := Bool × I × J
abbrev History (I J : Type*) := List (ObservedTurn I J)

/-- A policy can choose actions using the whole observed history.
The Boolean in each past turn records the publicly observed order. -/
structure MaxPolicy (I J : Type*) where
  first : History I J → I
  answer : History I J → J → I

structure MinPolicy (I J : Type*) where
  first : History I J → J
  answer : History I J → I → J

namespace MaxPolicy

variable {I J : Type*}

def after (policy : MaxPolicy I J) (turn : ObservedTurn I J) : MaxPolicy I J :=
  ⟨fun h => policy.first (turn::h), fun h j => policy.answer (turn::h) j⟩

def truncate : MaxPolicy I J → (n : ℕ) → MaxPlan I J n
  | _, 0 => .nil
  | policy, n+1 => .turn (policy.first []) (policy.answer [])
      (fun r i j => truncate (policy.after (r,i,j)) n)

variable [Nonempty I]

/-- Extend a finite plan by arbitrary choices after the specified horizon. -/
def ofPlan : {n : ℕ} → MaxPlan I J n → MaxPolicy I J
  | 0, .nil => ⟨fun _ => Classical.choice inferInstance, fun _ _ => Classical.choice inferInstance⟩
  | _+1, .turn first answer next =>
    ⟨fun h => match h with
      | [] => first
      | (r,i,j)::h => (ofPlan (next r i j)).first h,
     fun h => match h with
      | [] => answer
      | (r,i,j)::h => (ofPlan (next r i j)).answer h⟩

theorem truncate_ofPlan {n : ℕ} (plan : MaxPlan I J n) :
    (ofPlan plan).truncate n = plan := by
  induction n with
  | zero => cases plan; rfl
  | succ n ih =>
    cases plan with
    | turn first answer next =>
      rw [truncate]
      have hfirst : (ofPlan (MaxPlan.turn first answer next)).first [] = first := by rw [ofPlan]
      have hanswer : (ofPlan (MaxPlan.turn first answer next)).answer [] = answer := by rw [ofPlan]
      rw [hfirst,hanswer]
      congr 1
      funext r i j
      have hafter : (ofPlan (MaxPlan.turn first answer next)).after (r,i,j) =
          ofPlan (next r i j) := by rw [ofPlan,after]
      rw [hafter]
      exact ih _

end MaxPolicy

namespace MinPolicy

variable {I J : Type*}

def after (policy : MinPolicy I J) (turn : ObservedTurn I J) : MinPolicy I J :=
  ⟨fun h => policy.first (turn::h), fun h i => policy.answer (turn::h) i⟩

def truncate : MinPolicy I J → (n : ℕ) → MinPlan I J n
  | _, 0 => .nil
  | policy, n+1 => .turn (policy.first []) (policy.answer [])
      (fun r i j => truncate (policy.after (r,i,j)) n)

variable [Nonempty J]

def ofPlan : {n : ℕ} → MinPlan I J n → MinPolicy I J
  | 0, .nil => ⟨fun _ => Classical.choice inferInstance, fun _ _ => Classical.choice inferInstance⟩
  | _+1, .turn first answer next =>
    ⟨fun h => match h with
      | [] => first
      | (r,i,j)::h => (ofPlan (next r i j)).first h,
     fun h => match h with
      | [] => answer
      | (r,i,j)::h => (ofPlan (next r i j)).answer h⟩

theorem truncate_ofPlan {n : ℕ} (plan : MinPlan I J n) :
    (ofPlan plan).truncate n = plan := by
  induction n with
  | zero => cases plan; rfl
  | succ n ih =>
    cases plan with
    | turn first answer next =>
      rw [truncate]
      have hfirst : (ofPlan (MinPlan.turn first answer next)).first [] = first := by rw [ofPlan]
      have hanswer : (ofPlan (MinPlan.turn first answer next)).answer [] = answer := by rw [ofPlan]
      rw [hfirst,hanswer]
      congr 1
      funext r i j
      have hafter : (ofPlan (MinPlan.turn first answer next)).after (r,i,j) =
          ofPlan (next r i j) := by rw [ofPlan,after]
      rw [hafter]
      exact ih _

end MinPolicy

namespace Game

variable {X I J : Type*} [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- A single Min policy forces an exact visit in expected time at most C
against every opposing policy. The comparison uses all integer truncations
of the hitting time, whose expectations increase to the actual expectation.
In the absorbing game each actual payment until the target is one.
For the fair rule the expectation includes the observed order coins. -/
def ForcesMinVisit (rule : Rule) (x target : X) (C : ℝ) : Prop :=
  ∃ policy : MinPolicy I J, ∀ opponent : MaxPolicy I J, ∀ n,
    (G.visitGame target).planPayoff rule 1 1 n
      (opponent.truncate n) (policy.truncate n) x ≤ C

theorem ForcesMinVisit.visitBound (rule : Rule) (x target : X) (C : ℝ)
    (h : G.ForcesMinVisit rule x target C) : G.MinVisitBound rule x target C := by
  obtain ⟨policy,hpolicy⟩ := h
  intro n
  let H := G.visitGame target
  let maxPlan := H.maxOptimal rule 1 1 n x
  have hval := H.evaluation_le_maxOptimal rule 1 1 zero_le_one n x (policy.truncate n)
  have hp := hpolicy (MaxPolicy.ofPlan maxPlan) n
  rw [MaxPolicy.truncate_ofPlan] at hp
  exact hval.trans hp

/-- Concatenation estimate for the finite optimal hitting costs. It follows
directly by backward comparison with the sum of the two costs, independent
of the answer order. -/
theorem hitCost_triangle (rule : Rule) (target middle : X) {C : ℝ} (hC : 0 ≤ C)
    (hvisit : G.MinVisitBound rule middle target C) (n : ℕ) (x : X) :
    G.hitCost rule target n x ≤ G.hitCost rule middle n x+C := by
  induction n generalizing x with
  | zero => simp [hC]
  | succ n ih =>
    by_cases hx : x = target
    · subst x
      rw [hitCost_at_target]
      exact add_nonneg (G.hitCost_nonneg rule middle target _) hC
    by_cases hm : x = middle
    · subst x
      rw [hitCost_at_target,zero_add]
      exact hvisit _
    rw [G.hitCost_succ rule hx,G.hitCost_succ rule hm]
    have hmono := matrixValue_mono rule (fun i j => ih (G.next x i j))
    rw [matrixValue_add_const] at hmono
    linarith

theorem MinVisitBound.trans (rule : Rule) (x y z : X) {A B : ℝ}
    (hA : G.MinVisitBound rule x y A) (hB : G.MinVisitBound rule y z B) :
    G.MinVisitBound rule x z (A+B) := by
  have hB₀ : 0 ≤ B := by simpa using hB 0
  intro n
  have h := G.hitCost_triangle rule z y hB₀ hB n x
  linarith [hA n]

/-- Concatenation along a prescribed list of sites gives at most the sum
of the bounded unit-visit costs. -/
theorem visitBound_path (rule : Rule) (A : ℝ) (path : ℕ → X) (k : ℕ)
    (hstep : ∀ i < k, G.MinVisitBound rule (path i) (path (i+1)) A) :
    G.MinVisitBound rule (path 0) (path k) (A*k) := by
  induction k with
  | zero =>
    intro n
    simp
  | succ k ih =>
    have hprev := ih (fun i hi => hstep i (hi.trans (Nat.lt_succ_self _)))
    have hlast := hstep k (Nat.lt_succ_self _)
    have h := MinVisitBound.trans G rule (path 0) (path k) (path (k+1)) hprev hlast
    intro n
    have hn := h n
    push_cast
    linarith

end Game
end
end FiniteRange.Games
