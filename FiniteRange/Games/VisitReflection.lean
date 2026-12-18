import FiniteRange.Games.VisitSign

/-! S1/S2: exchanging the roles in a visiting game exchanges the public
announcement order, while the visit payment remains one per unabsorbed
turn. Reflecting observed histories transports a single strategy and
all opposing policies. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def reflectTurn (t : ObservedTurn I J) : ObservedTurn J I := (!t.1,t.2.2,t.2.1)

def MaxPolicy.reflect (p : MaxPolicy I J) : MinPolicy J I :=
  ⟨fun h => p.first (h.map reflectTurn),fun h j => p.answer (h.map reflectTurn) j⟩

def MinPolicy.reflect (p : MinPolicy I J) : MaxPolicy J I :=
  ⟨fun h => p.first (h.map reflectTurn),fun h i => p.answer (h.map reflectTurn) i⟩

theorem reflectTurn_reflect (t : ObservedTurn I J) : reflectTurn (reflectTurn t)=t := by
  obtain ⟨r,i,j⟩ := t
  cases r <;> rfl

theorem MaxPolicy.reflect_reflect (p : MaxPolicy I J) : p.reflect.reflect=p := by
  cases p
  simp [MaxPolicy.reflect,MinPolicy.reflect,List.map_map,Function.comp_def,reflectTurn_reflect]

theorem MinPolicy.reflect_reflect (p : MinPolicy I J) : p.reflect.reflect=p := by
  cases p
  simp [MaxPolicy.reflect,MinPolicy.reflect,List.map_map,Function.comp_def,reflectTurn_reflect]

theorem MaxPolicy.reflect_after (p : MaxPolicy I J) (r : Bool) (i : I) (j : J) :
    p.reflect.after (r,j,i)=(p.after (!r,i,j)).reflect := by
  cases r <;> rfl

theorem MinPolicy.reflect_after (p : MinPolicy I J) (r : Bool) (i : I) (j : J) :
    p.reflect.after (r,j,i)=(p.after (!r,i,j)).reflect := by
  cases r <;> rfl

namespace Game

variable (G : Game X I J) [DecidableEq X]

theorem visit_policy_reflect (rule : Rule) (target : X) (n : ℕ) (max : MaxPolicy I J)
    (min : MinPolicy I J) (x : X) :
    (G.reflect.visitGame target).policyPayoff rule.reflect 1 1 n min.reflect max.reflect x =
      (G.visitGame target).policyPayoff rule 1 1 n max min x := by
  induction n generalizing max min x with
  | zero => rfl
  | succ n ih =>
    have hn (i : I) (j : J) : (G.reflect.visitGame target).next x j i = (G.visitGame target).next x i j := rfl
    have hg (i : I) (j : J) : (G.reflect.visitGame target).reward x j i = (G.visitGame target).reward x i j := rfl
    have hm₁ : min.reflect.first []=min.first [] := rfl
    have hm₂ : min.reflect.answer [] (max.first [])=min.answer [] (max.first []) := rfl
    have hM₁ : max.reflect.first []=max.first [] := rfl
    have hM₂ : max.reflect.answer [] (min.first [])=max.answer [] (min.first []) := rfl
    cases rule <;> simp only [Rule.reflect] at ih <;> simp only [Rule.reflect,policyPayoff,hm₁,hm₂,hM₁,hM₂,hn,hg,
      MaxPolicy.reflect_after,MinPolicy.reflect_after,Bool.not_true,Bool.not_false,ih]
    <;> ring

def ForcesMaxVisit (rule : Rule) (x target : X) (C : ℝ) : Prop :=
  ∃ policy : MaxPolicy I J, ∀ opponent : MinPolicy I J, ∀ n,
    (G.visitGame target).planPayoff rule 1 1 n
      (policy.truncate n) (opponent.truncate n) x ≤ C

theorem ForcesMaxVisit.reflect (rule : Rule) (x target : X) (C : ℝ)
    (h : G.ForcesMaxVisit rule x target C) : G.reflect.ForcesMinVisit rule.reflect x target C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.reflect,fun opp n => ?_⟩
  rw [← policyPayoff_truncate]
  have hh := G.visit_policy_reflect rule target n p opp.reflect x
  rw [MaxPolicy.reflect_reflect] at hh
  rw [hh,policyPayoff_truncate]
  exact hp opp.reflect n

end Game

/-- A positive projected drift cannot be forced in the opposite game by
Max when Min can maintain a nonpositive expected increment. -/
theorem max_visit_symbol_positive {X : Type*} [AddCommGroup X] [DecidableEq X]
    (q : I → J → X) (g : X→I→J→ℝ) (p : X→+ ℝ)
    (rule : Rule) {B C : ℝ} (hB : 0≤B) (hjump : ∀ i j, |p (q i j)|≤B)
    (x y : X) (hpos : p x<p y) (hvisit : (latticeGame q g).ForcesMaxVisit rule x y C) :
    0 < matrixValue rule (fun i j => p (q i j)) := by
  have hv := Game.ForcesMaxVisit.reflect (latticeGame q g) rule x y C hvisit
  have hh := min_visit_symbol_negative (fun j i => q i j) (fun x j i => -g x i j) (-p)
    rule.reflect hB (fun j i => by simpa using hjump i j) x y (by simpa using neg_lt_neg hpos) hv
  rw [show (fun j i => (-p) (q i j))=(fun j i => -p (q i j)) by rfl,matrixValue_reflect] at hh
  linarith

end
end FiniteRange.Games
