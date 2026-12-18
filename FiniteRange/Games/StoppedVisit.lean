import FiniteRange.Games.DiscountPolicy
import FiniteRange.Games.Affine
import Mathlib.Analysis.PSeries

/-! S2: stopped projected displacement under actual finite policy
expectations. An integrable exact visit cannot move against a
nonnegative pure drift that Max can maintain at every observed turn. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- Expected terminal readout after n turns, with expectation over the
fresh public fair order coin at each turn. -/
def terminalExpectation (rule : Rule) (f : X → ℝ) :
    ℕ → MaxPolicy I J → MinPolicy I J → X → ℝ
  | 0,_,_,x => f x
  | n+1,max,min,x =>
    let i := max.first []
    let j := min.first []
    let j' := min.answer [] i
    let i' := max.answer [] j
    let v₁ := terminalExpectation rule f n
      (max.after (true,i,j')) (min.after (true,i,j')) (G.next x i j')
    let v₂ := terminalExpectation rule f n
      (max.after (false,i',j)) (min.after (false,i',j)) (G.next x i' j)
    match rule with
    | .maxFirst => v₁
    | .minFirst => v₂
    | .fair => (v₁+v₂)/2

variable [DecidableEq X]

def survivalProb (rule : Rule) (target : X) (n : ℕ) (max : MaxPolicy I J) (min : MinPolicy I J)
    (x : X) : ℝ :=
  (G.visitGame target).terminalExpectation rule (fun y => if y=target then 0 else 1)
    n max min x

theorem terminalExpectation_at_target (rule : Rule) (target : X) (f : X → ℝ)
    (n : ℕ) (max : MaxPolicy I J) (min : MinPolicy I J) :
    (G.visitGame target).terminalExpectation rule f n max min target = f target := by
  induction n generalizing max min with
  | zero => rfl
  | succ n ih =>
    have hn (i : I) (j : J) : (G.visitGame target).next target i j = target := by
      simp [visitGame]
    cases rule <;> simp only [terminalExpectation,hn,ih] <;> ring

theorem survivalProb_nonneg (rule : Rule) (target : X) (n : ℕ) (max : MaxPolicy I J)
    (min : MinPolicy I J) (x : X) : 0≤G.survivalProb rule target n max min x := by
  unfold survivalProb
  induction n generalizing x max min with
  | zero => exact ite_nonneg (by norm_num) (by norm_num)
  | succ n ih =>
    cases rule
    · exact ih _ _ _
    · exact ih _ _ _
    · simp only [terminalExpectation]
      exact div_nonneg (add_nonneg (ih _ _ _) (ih _ _ _)) (by norm_num)

theorem hit_policy_increment (rule : Rule) (target : X)
    (n : ℕ) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    (G.visitGame target).policyPayoff rule 1 1 (n+1) max min x -
        (G.visitGame target).policyPayoff rule 1 1 n max min x =
      G.survivalProb rule target n max min x := by
  induction n generalizing x max min with
  | zero => cases rule <;> simp [policyPayoff,survivalProb,terminalExpectation,visitGame] <;> split <;> norm_num
  | succ n ih =>
    let H := G.visitGame target
    let i := max.first []
    let j := min.first []
    let j' := min.answer [] i
    let i' := max.answer [] j
    let A := max.after (true,i,j')
    let B := min.after (true,i,j')
    let C := max.after (false,i',j)
    let D := min.after (false,i',j)
    let y := H.next x i j'
    let z := H.next x i' j
    have h₁ := ih A B y
    have h₂ := ih C D z
    cases rule
    · change 1*H.reward x i j'+1*H.policyPayoff _ 1 1 (n+1) A B y -
        (1*H.reward x i j'+1*H.policyPayoff _ 1 1 n A B y) = G.survivalProb _ target n A B y
      linarith
    · change 1*H.reward x i' j+1*H.policyPayoff _ 1 1 (n+1) C D z -
        (1*H.reward x i' j+1*H.policyPayoff _ 1 1 n C D z) = G.survivalProb _ target n C D z
      linarith
    · change ((1*H.reward x i j'+1*H.policyPayoff _ 1 1 (n+1) A B y)+
        (1*H.reward x i' j+1*H.policyPayoff _ 1 1 (n+1) C D z))/2 -
        ((1*H.reward x i j'+1*H.policyPayoff _ 1 1 n A B y)+
        (1*H.reward x i' j+1*H.policyPayoff _ 1 1 n C D z))/2 =
        (G.survivalProb _ target n A B y+G.survivalProb _ target n C D z)/2
      linarith

theorem hit_policy_sum (rule : Rule) (target : X) (n : ℕ) (max : MaxPolicy I J)
    (min : MinPolicy I J) (x : X) :
    (G.visitGame target).policyPayoff rule 1 1 n max min x =
      ∑ k ∈ Finset.range n, G.survivalProb rule target k max min x := by
  induction n with
  | zero => simp [policyPayoff]
  | succ n ih =>
    rw [Finset.sum_range_succ,← ih]
    linarith [G.hit_policy_increment rule target n max min x]

/-- A single Min policy forcing an integrable visit gives a summable
survival sequence against every opposing policy. -/
theorem ForcesMinVisit.summable_survival (rule : Rule) (x target : X) (C : ℝ)
    (hvisit : G.ForcesMinVisit rule x target C) :
    ∃ min : MinPolicy I J, ∀ max : MaxPolicy I J,
      Summable (fun n => G.survivalProb rule target n max min x) := by
  obtain ⟨min,hmin⟩ := hvisit
  refine ⟨min,fun max => summable_of_sum_range_le (c := C)
    (fun n => G.survivalProb_nonneg rule target n max min x) ?_⟩
  intro n
  rw [← G.hit_policy_sum, (G.visitGame target).policyPayoff_truncate]
  exact hmin max n

/-- Terminal displacement relative to the absorbing target is bounded
by the maximal possible displacement times the probability of survival. -/
theorem terminalExpectation_target_bound (rule : Rule) (target : X) (f : X → ℝ)
    {B : ℝ} (hB : 0≤B) (hmove : ∀ x i j, |f (G.next x i j)-f x| ≤ B)
    (n : ℕ) (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) :
    |(G.visitGame target).terminalExpectation rule f n max min x-f target| ≤
      (B*n+|f x-f target|)*G.survivalProb rule target n max min x := by
  induction n generalizing x max min with
  | zero =>
    by_cases hx : x=target
    · subst x; simp [survivalProb,terminalExpectation]
    · simp [survivalProb,terminalExpectation,hx]
  | succ n ih =>
    by_cases hx : x=target
    · subst x
      rw [G.terminalExpectation_at_target]
      unfold survivalProb
      rw [G.terminalExpectation_at_target]
      simp
    let H := G.visitGame target
    have hb (r : Bool) (i : I) (j : J) :
        |H.terminalExpectation rule f n (max.after (r,i,j)) (min.after (r,i,j))
          (G.next x i j)-f target| ≤
        (B*(n+1)+|f x-f target|)*G.survivalProb rule target n
          (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j) := by
      have ht := ih (max.after (r,i,j)) (min.after (r,i,j)) (G.next x i j)
      have htri : |f (G.next x i j)-f target| ≤ B+|f x-f target| := by
        rw [show f (G.next x i j)-f target =
          (f (G.next x i j)-f x)+(f x-f target) by ring]
        exact (abs_add_le _ _).trans (add_le_add_left (hmove x i j) _)
      exact ht.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith)
        (G.survivalProb_nonneg rule target n _ _ _))
    have hn (i : I) (j : J) : (G.visitGame target).next x i j = G.next x i j := by
      simp [visitGame,hx]
    cases rule
    · simpa only [survivalProb,terminalExpectation,hn,Nat.cast_succ] using
        hb true (max.first []) (min.answer [] (max.first []))
    · simpa only [survivalProb,terminalExpectation,hn,Nat.cast_succ] using
        hb false (max.answer [] (min.first [])) (min.first [])
    · let i := max.first []
      let j := min.first []
      have h₁ := hb true i (min.answer [] i)
      have h₂ := hb false (max.answer [] j) j
      unfold survivalProb at h₁ h₂ ⊢
      simp only [terminalExpectation,hn,Nat.cast_succ]
      rw [show ∀ a b c : ℝ, (a+b)/2-c = ((a-c)+(b-c))/2 by intros; ring,
        abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact (abs_add_le _ _).trans (by dsimp [H,i,j] at h₁ h₂; linarith)

end Game
end
end FiniteRange.Games
