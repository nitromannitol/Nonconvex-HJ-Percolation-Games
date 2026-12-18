import FiniteRange.Games.Affine

/-! L8's stationary plan for a fixed order. The controlled successor
relation retains precisely all possible Min replies. Upper comparison
of the dual operator uses just these successors. -/
namespace FiniteRange.Games
noncomputable section
namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Max's optimal response to Min for a given continuation height W. -/
def planFirst (G : Game X I J) (W : X → ℝ) (x : X) : I :=
  argmax (fun i => finiteMin (fun j => G.reward x i j-W (G.next x i j)))

def planSecond (G : Game X I J) (W : X → ℝ) (x : X) (j : J) : I :=
  argmax (fun i => G.reward x i j-W (G.next x i j))

def planAction (G : Game X I J) (rule : Rule) (W : X → ℝ) (x : X) (j : J) : I :=
  if rule=.maxFirst then G.planFirst W x else G.planSecond W x j

def planNext (G : Game X I J) (rule : Rule) (W : X → ℝ) (x : X) (j : J) : X :=
  G.next x (G.planAction rule W x j) j

/-- Every selected leaf pays at least the game value, for either fixed
order. The bound includes all possible Min choices. -/
theorem plan_height_step (G : Game X I J) (rule : Rule) (hfixed : rule ≠ .fair)
    (W : X → ℝ) (x : X) (j : J) {c : ℝ}
    (hcontact : G.S rule W x ≤ W x-c) :
    W (G.planNext rule W x j) ≤ W x+G.reward x (G.planAction rule W x j) j-c := by
  have h : c-W x ≤ G.T rule (fun y => -W y) x := by
    unfold S at hcontact
    linarith
  cases rule with
  | maxFirst =>
    have hh : G.T .maxFirst (fun y => -W y) x ≤
        G.reward x (G.planFirst W x) j-W (G.next x (G.planFirst W x) j) := by
      change finiteMax (fun i => finiteMin (fun j => 1*G.reward x i j+1* -W (G.next x i j))) ≤ _
      simp only [one_mul,← sub_eq_add_neg]
      change finiteMin (fun j => G.reward x (G.planFirst W x) j-W (G.next x (G.planFirst W x) j)) ≤ _
      exact finiteMin_le _ _
    simp [planNext,planAction]
    linarith
  | minFirst =>
    have hh : G.T .minFirst (fun y => -W y) x ≤
        G.reward x (G.planSecond W x j) j-W (G.next x (G.planSecond W x j) j) := by
      change finiteMin (fun j => finiteMax (fun i => 1*G.reward x i j+1* -W (G.next x i j))) ≤ _
      simp only [one_mul,← sub_eq_add_neg]
      exact finiteMin_le (fun j => finiteMax (fun i => G.reward x i j-W (G.next x i j))) j
    simp [planNext,planAction]
    linarith
  | fair => exact (hfixed rfl).elim

/-- If every controlled successor obeys an upper bound on continuation
height minus reward, the dual operator obeys that bound. The upper
bound need not hold at successors outside Max's chosen plan. -/
theorem plan_upper (G : Game X I J) (rule : Rule) (hfixed : rule ≠ .fair)
    (W f : X → ℝ) (x : X) (b : ℝ)
    (h : ∀ j, f (G.planNext rule W x j)-G.reward x (G.planAction rule W x j) j ≤ b) :
    G.S rule f x ≤ b := by
  unfold S
  rw [neg_le]
  cases rule with
  | maxFirst =>
    change -b ≤ finiteMax (fun i => finiteMin (fun j => 1*G.reward x i j+1* -f (G.next x i j)))
    simp only [one_mul,← sub_eq_add_neg]
    refine le_trans ?_ (le_finiteMax (fun i => finiteMin (fun j => G.reward x i j-f (G.next x i j))) (G.planFirst W x))
    apply le_finiteMin
    intro j
    have hh := h j
    simp [planNext,planAction] at hh
    linarith
  | minFirst =>
    change -b ≤ finiteMin (fun j => finiteMax (fun i => 1*G.reward x i j+1* -f (G.next x i j)))
    simp only [one_mul,← sub_eq_add_neg]
    apply le_finiteMin
    intro j
    refine (show -b ≤ G.reward x (G.planSecond W x j) j-f (G.next x (G.planSecond W x j) j) from ?_).trans
      (le_finiteMax (fun i => G.reward x i j-f (G.next x i j)) (G.planSecond W x j))
    have hh := h j
    simp [planNext,planAction] at hh
    linarith
  | fair => exact (hfixed rfl).elim

end Game
end
end FiniteRange.Games
