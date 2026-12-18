import FiniteRange.Games.Bellman

/-! ## S1: backward induction for actual finite play

A plan fixes a first action, a response to each possible observed opposing
first action, and a continuation plan for every possible public order and
observed pair of actions. Thus plans can use the complete observed history.
-/

namespace FiniteRange.Games

noncomputable section

/-- True denotes Max announcing first, false denotes Min announcing first. -/
inductive MaxPlan (I J : Type*) : ℕ → Type _
  | nil : MaxPlan I J 0
  | turn {n : ℕ} (first : I) (answer : J → I)
      (next : Bool → I → J → MaxPlan I J n) : MaxPlan I J (n + 1)

/-- Min's plans, with the same two public orders and full observation. -/
inductive MinPlan (I J : Type*) : ℕ → Type _
  | nil : MinPlan I J 0
  | turn {n : ℕ} (first : J) (answer : I → J)
      (next : Bool → I → J → MinPlan I J n) : MinPlan I J (n + 1)

namespace Game

variable {X I J : Type*} (G : Game X I J)

/-- Actual expected weighted payment of a pair of plans. For the fair order
both branches have probability 1/2, independently on every subsequent turn.
The kth payment (k counted from zero) has weight a * b^k. -/
def planPayoff (rule : Rule) (a b : ℝ) :
    (n : ℕ) → MaxPlan I J n → MinPlan I J n → X → ℝ
  | 0, .nil, .nil, _ => 0
  | n + 1, .turn i answerMax nextMax, .turn j answerMin nextMin, x =>
    let j' := answerMin i
    let i' := answerMax j
    let maxFirst := a * G.reward x i j' +
      b * planPayoff rule a b n (nextMax true i j') (nextMin true i j') (G.next x i j')
    let minFirst := a * G.reward x i' j +
      b * planPayoff rule a b n (nextMax false i' j) (nextMin false i' j) (G.next x i' j)
    match rule with
    | .maxFirst => maxFirst
    | .minFirst => minFirst
    | .fair => (maxFirst + minFirst) / 2

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Matrix of weighted reward and optimal continuation for a remaining
turn count of n+1. -/
def continuationMatrix (rule : Rule) (a b : ℝ) (n : ℕ) (x : X) (i : I) (j : J) : ℝ :=
  a * G.reward x i j + b * G.evaluation rule a b n (G.next x i j)

/-- Max's backward-induction plan. At a first move maximize the row
minimum. When responding, maximize the observed column. -/
def maxOptimal (rule : Rule) (a b : ℝ) : (n : ℕ) → X → MaxPlan I J n
  | 0, _ => .nil
  | n + 1, x =>
    let pay := G.continuationMatrix rule a b n x
    .turn (argmax (fun i => finiteMin (pay i))) (fun j => argmax (fun i => pay i j))
      (fun _ i j => maxOptimal rule a b n (G.next x i j))

/-- Min's backward-induction plan. At a first move minimize the column
maximum. When responding, minimize the observed row. -/
def minOptimal (rule : Rule) (a b : ℝ) : (n : ℕ) → X → MinPlan I J n
  | 0, _ => .nil
  | n + 1, x =>
    let pay := G.continuationMatrix rule a b n x
    .turn (argmin (fun j => finiteMax (fun i => pay i j))) (fun i => argmin (pay i))
      (fun _ i j => minOptimal rule a b n (G.next x i j))

theorem evaluation_le_maxOptimal (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    (n : ℕ) (x : X) (opponent : MinPlan I J n) :
    G.evaluation rule a b n x ≤
      G.planPayoff rule a b n (G.maxOptimal rule a b n x) opponent x := by
  induction n generalizing x with
  | zero =>
    cases opponent
    rfl
  | succ n ih =>
    cases opponent with
    | turn j answer next =>
      let pay := G.continuationMatrix rule a b n x
      let i₁ := argmax (fun i => finiteMin (pay i))
      let i₂ := argmax (fun i => pay i j)
      have h₁ : maxFirstValue pay ≤ pay i₁ (answer i₁) :=
        finiteMin_le (pay i₁) (answer i₁)
      have h₂ : minFirstValue pay ≤ pay i₂ j :=
        finiteMin_le (fun j => finiteMax (fun i => pay i j)) j
      have h₃ : pay i₁ (answer i₁) ≤ a * G.reward x i₁ (answer i₁) +
          b * G.planPayoff rule a b n (G.maxOptimal rule a b n (G.next x i₁ (answer i₁)))
            (next true i₁ (answer i₁)) (G.next x i₁ (answer i₁)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _) hb) _
      have h₄ : pay i₂ j ≤ a * G.reward x i₂ j +
          b * G.planPayoff rule a b n (G.maxOptimal rule a b n (G.next x i₂ j))
            (next false i₂ j) (G.next x i₂ j) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _) hb) _
      have hmax := h₁.trans h₃
      have hmin := h₂.trans h₄
      change matrixValue rule pay ≤ _
      cases rule
      · exact hmax
      · exact hmin
      · change (maxFirstValue pay + minFirstValue pay) / 2 ≤
          ((a * G.reward x i₁ (answer i₁) +
              b * G.planPayoff .fair a b n (G.maxOptimal .fair a b n (G.next x i₁ (answer i₁)))
                (next true i₁ (answer i₁)) (G.next x i₁ (answer i₁))) +
            (a * G.reward x i₂ j +
              b * G.planPayoff .fair a b n (G.maxOptimal .fair a b n (G.next x i₂ j))
                (next false i₂ j) (G.next x i₂ j))) / 2
        linarith

theorem minOptimal_le_evaluation (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    (n : ℕ) (x : X) (opponent : MaxPlan I J n) :
    G.planPayoff rule a b n opponent (G.minOptimal rule a b n x) x ≤
      G.evaluation rule a b n x := by
  induction n generalizing x with
  | zero =>
    cases opponent
    rfl
  | succ n ih =>
    cases opponent with
    | turn i answer next =>
      let pay := G.continuationMatrix rule a b n x
      let j₁ := argmin (pay i)
      let j₂ := argmin (fun j => finiteMax (fun i => pay i j))
      have h₁ : pay i j₁ ≤ maxFirstValue pay :=
        le_finiteMax (fun i => finiteMin (pay i)) i
      have h₂ : pay (answer j₂) j₂ ≤ minFirstValue pay :=
        le_finiteMax (fun i => pay i j₂) (answer j₂)
      have h₃ : a * G.reward x i j₁ +
          b * G.planPayoff rule a b n (next true i j₁)
            (G.minOptimal rule a b n (G.next x i j₁)) (G.next x i j₁) ≤ pay i j₁ :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _) hb) _
      have h₄ : a * G.reward x (answer j₂) j₂ +
          b * G.planPayoff rule a b n (next false (answer j₂) j₂)
            (G.minOptimal rule a b n (G.next x (answer j₂) j₂)) (G.next x (answer j₂) j₂) ≤
          pay (answer j₂) j₂ :=
        add_le_add_right (mul_le_mul_of_nonneg_left (ih _ _) hb) _
      have hmax := h₃.trans h₁
      have hmin := h₄.trans h₂
      change _ ≤ matrixValue rule pay
      cases rule
      · exact hmax
      · exact hmin
      · change ((a * G.reward x i j₁ +
            b * G.planPayoff .fair a b n (next true i j₁)
              (G.minOptimal .fair a b n (G.next x i j₁)) (G.next x i j₁)) +
          (a * G.reward x (answer j₂) j₂ +
            b * G.planPayoff .fair a b n (next false (answer j₂) j₂)
              (G.minOptimal .fair a b n (G.next x (answer j₂) j₂)) (G.next x (answer j₂) j₂))) / 2 ≤
          (maxFirstValue pay + minFirstValue pay) / 2
        linarith

/-- The actual finite game has a value: each player has a pure plan attaining
their side of the same bound against every plan of the opposing player. -/
theorem finite_game_value (rule : Rule) (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : X) :
    ∃ maxPlan : MaxPlan I J n, ∃ minPlan : MinPlan I J n,
      (∀ min, G.evaluation rule a b n x ≤ G.planPayoff rule a b n maxPlan min x) ∧
      (∀ max, G.planPayoff rule a b n max minPlan x ≤ G.evaluation rule a b n x) :=
  ⟨G.maxOptimal rule a b n x, G.minOptimal rule a b n x,
    G.evaluation_le_maxOptimal rule a b hb n x, G.minOptimal_le_evaluation rule a b hb n x⟩

end Game
end
end FiniteRange.Games
