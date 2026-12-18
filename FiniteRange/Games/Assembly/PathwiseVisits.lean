import FiniteRange.Games.RealizedPayoff
import FiniteRange.Games.Assembly.LatticeOrders

/-! G1(i)/S2. A single visiting policy whose truncated hitting time is
bounded for every public order sequence has the same bound on its
actual expected hitting time under each of the announcement rules. -/
namespace FiniteRange.Games
noncomputable section
namespace Game
variable {I J X : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem planPayoff_le_some_realized (G : Game X I J) (rule : Rule) (a b : ℝ)
    (hb : 0≤b) (n : ℕ) (max : MaxPlan I J n) (min : MinPlan I J n) (x : X) :
    ∃ orders : Fin n→Bool, G.planPayoff rule a b n max min x≤
      G.realizedPayoff a b n max min orders x := by
  induction n generalizing x with
  | zero =>
    cases max; cases min
    exact ⟨Fin.elim0,le_rfl⟩
  | succ n ih =>
    cases max with
    | turn i answerMax nextMax =>
      cases min with
      | turn j answerMin nextMin =>
        let j' := answerMin i
        let i' := answerMax j
        let y := G.next x i j'
        let z := G.next x i' j
        obtain ⟨s,hs⟩ := ih (nextMax true i j') (nextMin true i j') y
        obtain ⟨t,ht⟩ := ih (nextMax false i' j) (nextMin false i' j) z
        let u := a*G.reward x i j'+b*G.planPayoff rule a b n (nextMax true i j') (nextMin true i j') y
        let v := a*G.reward x i' j+b*G.planPayoff rule a b n (nextMax false i' j) (nextMin false i' j) z
        have h₁ : u≤G.realizedPayoff a b (n+1) (.turn i answerMax nextMax)
            (.turn j answerMin nextMin) (Fin.cons true s) x := by
          simpa only [realizedPayoff,Fin.cons_zero,if_true,Fin.cons_succ,u,y,j'] using
            add_le_add_right (mul_le_mul_of_nonneg_left hs hb) (a*G.reward x i j')
        have h₂ : v≤G.realizedPayoff a b (n+1) (.turn i answerMax nextMax)
            (.turn j answerMin nextMin) (Fin.cons false t) x := by
          simpa only [realizedPayoff,Fin.cons_zero,Bool.false_eq_true,if_false,Fin.cons_succ,v,z,i'] using
            add_le_add_right (mul_le_mul_of_nonneg_left ht hb) (a*G.reward x i' j)
        cases rule
        · exact ⟨Fin.cons true s,h₁⟩
        · exact ⟨Fin.cons false t,h₂⟩
        · obtain h|h := le_total u v
          · exact ⟨Fin.cons false t,(show (u+v)/2≤v by linarith only [h]).trans h₂⟩
          · exact ⟨Fin.cons true s,(show (u+v)/2≤u by linarith only [h]).trans h₁⟩

variable [DecidableEq X]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem forcesMinVisit_of_pathwise (G : Game X I J) (rule : Rule) (x y : X) (C : ℝ)
    (h : ∃ min : MinPolicy I J, ∀ max : MaxPolicy I J, ∀ n : ℕ, ∀ orders : Fin n→Bool,
      (G.visitGame y).realizedPayoff 1 1 n (max.truncate n) (min.truncate n) orders x≤C) :
    G.ForcesMinVisit rule x y C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun opp n => ?_⟩
  obtain ⟨s,hs⟩ := (G.visitGame y).planPayoff_le_some_realized rule 1 1 zero_le_one n
    (opp.truncate n) (p.truncate n) x
  exact hs.trans (hp opp n s)

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem forcesMaxVisit_of_pathwise (G : Game X I J) (rule : Rule) (x y : X) (C : ℝ)
    (h : ∃ max : MaxPolicy I J, ∀ min : MinPolicy I J, ∀ n : ℕ, ∀ orders : Fin n→Bool,
      (G.visitGame y).realizedPayoff 1 1 n (max.truncate n) (min.truncate n) orders x≤C) :
    G.ForcesMaxVisit rule x y C := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun opp n => ?_⟩
  obtain ⟨s,hs⟩ := (G.visitGame y).planPayoff_le_some_realized rule 1 1 zero_le_one n
    (p.truncate n) (opp.truncate n) x
  exact hs.trans (hp opp n s)

end Game

variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem linearVisits_of_pathwise (q : I→J→Site d) (rule : Rule) (C : ℝ)
    (h : let G := latticeGame q (fun _ _ _ => 0)
      (∀ x y, y-x∈moveGroup q → ∃ min : MinPolicy I J, ∀ max : MaxPolicy I J,
        ∀ n : ℕ, ∀ orders : Fin n→Bool,
        (G.visitGame y).realizedPayoff 1 1 n (max.truncate n) (min.truncate n) orders x≤C*dist (embed x) (embed y)) ∨
      (∀ x y, y-x∈moveGroup q → ∃ max : MaxPolicy I J, ∀ min : MinPolicy I J,
        ∀ n : ℕ, ∀ orders : Fin n→Bool,
        (G.visitGame y).realizedPayoff 1 1 n (max.truncate n) (min.truncate n) orders x≤C*dist (embed x) (embed y))) :
    LinearVisits q rule C := by
  rcases h with h|h
  · exact Or.inl fun x y hz => Game.forcesMinVisit_of_pathwise _ rule x y _ (h x y hz)
  · exact Or.inr fun x y hz => Game.forcesMaxVisit_of_pathwise _ rule x y _ (h x y hz)

end
end FiniteRange.Games
