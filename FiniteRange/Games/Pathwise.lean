import FiniteRange.Games.CounterStrategies
import FiniteRange.Games.Strategy

/-! C2: realization against arbitrary public order sequences. A row
strategy can ignore the observed column, and a column strategy can ignore
the observed row. The max-first and min-first values give pathwise bounds
against every opponent with these strategies. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- Actual weighted payoff for a specified public order sequence, with
both players' plans allowed to observe the preceding choices. -/
def realizedPayoff (a b : ℝ) :
    (n : ℕ) → MaxPlan I J n → MinPlan I J n → (Fin n → Bool) → X → ℝ
  | 0,.nil,.nil,_,_ => 0
  | n+1,.turn i im inext,.turn j jm jnext,orders,x =>
    if orders 0 then
      let j' := jm i
      a*G.reward x i j'+b*realizedPayoff a b n
        (inext true i j') (jnext true i j') (fun k => orders k.succ) (G.next x i j')
    else
      let i' := im j
      a*G.reward x i' j+b*realizedPayoff a b n
        (inext false i' j) (jnext false i' j) (fun k => orders k.succ) (G.next x i' j)

/-- Max always chooses an optimal max-first row, regardless of order. -/
def robustMax (a b : ℝ) : (n : ℕ) → X → MaxPlan I J n
  | 0,_ => .nil
  | n+1,x =>
    let pay := G.continuationMatrix .maxFirst a b n x
    let i := argmax (fun i => finiteMin (pay i))
    .turn i (fun _ => i) (fun _ i j => robustMax a b n (G.next x i j))

/-- Min always chooses an optimal min-first column, regardless of order. -/
def robustMin (a b : ℝ) : (n : ℕ) → X → MinPlan I J n
  | 0,_ => .nil
  | n+1,x =>
    let pay := G.continuationMatrix .minFirst a b n x
    let j := argmin (fun j => finiteMax (fun i => pay i j))
    .turn j (fun _ => j) (fun _ i j => robustMin a b n (G.next x i j))

theorem robustMax_guarantee (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : X)
    (opponent : MinPlan I J n) (orders : Fin n → Bool) :
    G.evaluation .maxFirst a b n x ≤
      G.realizedPayoff a b n (G.robustMax a b n x) opponent orders x := by
  induction n generalizing x with
  | zero => cases opponent; rfl
  | succ n ih =>
    cases opponent with
    | turn j answer next =>
      let pay := G.continuationMatrix .maxFirst a b n x
      let i := argmax (fun i => finiteMin (pay i))
      have hrow (j : J) : G.evaluation .maxFirst a b (n+1) x ≤ pay i j :=
        finiteMin_le (pay i) j
      have hbranch (r : Bool) (j : J) : G.evaluation .maxFirst a b (n+1) x ≤
          a*G.reward x i j+b*G.realizedPayoff a b n (G.robustMax a b n (G.next x i j))
            (next r i j) (fun k => orders k.succ) (G.next x i j) :=
        (hrow j).trans (add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _ _) hb) _)
      by_cases hr : orders 0 = true
      · simpa only [robustMax,realizedPayoff,hr,if_true] using hbranch true (answer i)
      · simpa only [robustMax,realizedPayoff,hr,Bool.false_eq_true,if_false] using hbranch false j

theorem robustMin_guarantee (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : X)
    (opponent : MaxPlan I J n) (orders : Fin n → Bool) :
    G.realizedPayoff a b n opponent (G.robustMin a b n x) orders x ≤
      G.evaluation .minFirst a b n x := by
  induction n generalizing x with
  | zero => cases opponent; rfl
  | succ n ih =>
    cases opponent with
    | turn i answer next =>
      let pay := G.continuationMatrix .minFirst a b n x
      let j := argmin (fun j => finiteMax (fun i => pay i j))
      have hcol (i : I) : pay i j ≤ G.evaluation .minFirst a b (n+1) x :=
        le_finiteMax (fun i => pay i j) i
      have hbranch (r : Bool) (i : I) :
          a*G.reward x i j+b*G.realizedPayoff a b n
            (next r i j) (G.robustMin a b n (G.next x i j))
            (fun k => orders k.succ) (G.next x i j) ≤ G.evaluation .minFirst a b (n+1) x :=
        (add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _ _) hb) _).trans (hcol i)
      by_cases hr : orders 0 = true
      · simpa only [robustMin,realizedPayoff,hr,if_true] using hbranch true i
      · simpa only [robustMin,realizedPayoff,hr,Bool.false_eq_true,if_false] using hbranch false (answer j)

end Game

namespace Counterexample

variable {X : Type*} [AddCommGroup X]

/-- The counterexample has a pathwise finite value under every order
sequence simultaneously, since one column minimizes the rows together. -/
theorem pathwise_game_value (u : Bool → X) (ω : X → Bool → Bool)
    (rule : Rule) (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : X) :
    ∃ max : MaxPlan Row Column n, ∃ min : MinPlan Row Column n,
      (∀ opp orders, (game u ω).evaluation rule a b n x ≤
        (game u ω).realizedPayoff a b n max opp orders x) ∧
      (∀ opp orders, (game u ω).realizedPayoff a b n opp min orders x ≤
        (game u ω).evaluation rule a b n x) := by
  refine ⟨(game u ω).robustMax a b n x,(game u ω).robustMin a b n x,?_,?_⟩
  · intro opp orders
    rw [equal_rule_evaluation]
    exact (game u ω).robustMax_guarantee a b hb n x opp orders
  · intro opp orders
    rw [equal_rule_evaluation,← equal_rule_evaluation u ω .minFirst a b n x]
    exact (game u ω).robustMin_guarantee a b hb n x opp orders

/-- The long descent is a pathwise lower guarantee for the same planned
strategy against every opposing plan and every sequence of orders. -/
theorem pathwise_descent_lower (u : Bool → X) (ω : X → Bool → Bool) (n : ℕ) (x : X)
    (h : HasDescent u ω x n) :
    ∃ max : MaxPlan Row Column n, ∀ opp orders,
      (n:ℝ) ≤ (game u ω).realizedPayoff 1 1 n max opp orders x := by
  obtain ⟨max,min,hmax,_⟩ := pathwise_game_value u ω .maxFirst 1 1 zero_le_one n x
  refine ⟨max,fun opp orders => ?_⟩
  have hl := descent_lower u ω .maxFirst (a := 1) (b := 1) zero_le_one n x h
  rw [weightMass_one,one_mul] at hl
  exact hl.trans (hmax opp orders)

theorem pathwise_encounter_lower (u : Bool → X) (ω : X → Bool → Bool)
    (τ k : ℕ) (x : X) (h : EncounterWithin u (fun y => HasDescent u ω y k) x τ) :
    ∃ max : MaxPlan Row Column (τ+k), ∀ opp orders,
      (k:ℝ) ≤ (game u ω).realizedPayoff 1 1 (τ+k) max opp orders x := by
  obtain ⟨max,min,hmax,_⟩ := pathwise_game_value u ω .maxFirst 1 1 zero_le_one (τ+k) x
  exact ⟨max,fun opp orders => (encounter_total_lower u ω .maxFirst τ k x h).trans
    (hmax opp orders)⟩

/-- A positional column maintains a height identity for every path of
length up to N, including all possible early prefixes. -/
def pathWithColumn (u : Bool → X) (ω : X → Bool → Bool) (column : X → Column) :
    X → List Row → X × ℝ
  | x,[] => (x,0)
  | x,i::w =>
    let y := (game u ω).next x i (column x)
    let r := pathWithColumn u ω column y w
    (r.1,(game u ω).reward x i (column x)+r.2)

theorem safe_path_identity (u : Bool → X) (ω : X → Bool → Bool)
    (height : X →+ ℝ) (hu : ∀ i, height (u i)=1)
    (B : X → Prop) (A cap : ℝ) (hbelow : ∀ x, B x → -A ≤ height x)
    (hdown : ∀ x i, B x → ω x i=true → B (x-u i))
    (hsearch : ∀ x, B x → height x<cap → ∃ i, B (x+u i)) :
    ∃ col : X → Column, ∀ x (w : List Row), B x → height x+w.length ≤ cap →
      B (pathWithColumn u ω col x w).1 ∧
      2*(pathWithColumn u ω col x w).2 = w.length+height x-height (pathWithColumn u ω col x w).1 ∧
      (pathWithColumn u ω col x w).2 ≤ (w.length+height x+A)/2 := by
  classical
  have hsafe : ∀ x, B x ∧ height x<cap → ∃ j : Column, ∀ i : Row,
      B ((game u ω).next x i j) ∧ height ((game u ω).next x i j) ≤ height x+1 ∧
      2*(game u ω).reward x i j = 1+height x-height ((game u ω).next x i j) :=
    fun x hx => safe_column u ω height hu B x hx.1 (fun i => hdown x i hx.1) (hsearch x hx.1 hx.2)
  let col := fun x => if h : B x∧height x<cap then Classical.choose (hsafe x h) else (false,false,false)
  refine ⟨col,?_⟩
  intro x w
  induction w generalizing x with
  | nil =>
    intro hx hc
    simp [pathWithColumn,hx]
    linarith [hbelow x hx]
  | cons i w ih =>
    intro hx hc
    have hh : B x∧height x<cap := ⟨hx,by simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hc; linarith [show 0≤(w.length:ℝ) by positivity]⟩
    have hcol : col x = Classical.choose (hsafe x hh) := dif_pos hh
    obtain ⟨hy,hheight,hpay⟩ := Classical.choose_spec (hsafe x hh) i
    let y := (game u ω).next x i (col x)
    have hy' : B y := by rw [show y=(game u ω).next x i (Classical.choose (hsafe x hh)) by rw [← hcol]]; exact hy
    have hcap' : height y+w.length ≤ cap := by
      dsimp [y]
      rw [hcol]
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hc
      linarith
    obtain ⟨hB,he,hle⟩ := ih y hy' hcap'
    refine ⟨hB,?_,?_⟩
    all_goals simp only [pathWithColumn,List.length_cons,Nat.cast_add,Nat.cast_one]
    all_goals change _ at hpay
    all_goals rw [← hcol] at hpay
    all_goals dsimp [y] at he hle
    · linarith
    · have hfloor := hbelow (pathWithColumn u ω col y w).1 hB
      dsimp [y] at hfloor
      linarith

end Counterexample
end
end FiniteRange.Games
