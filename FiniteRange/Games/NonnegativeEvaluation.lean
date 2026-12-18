import FiniteRange.Games.Comparison

/-! Finite weighted evaluations are nonnegative and monotone in age
for nonnegative rewards and nonnegative weights. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem evaluation_nonneg (rule : Rule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpay : ∀ x i j, 0 ≤ G.reward x i j) (n : ℕ) (x : X) :
    0 ≤ G.evaluation rule a b n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evaluation_succ, bellman, ← matrixValue_const (I := I) (J := J) rule 0]
    apply matrixValue_mono
    intro i j
    exact add_nonneg (mul_nonneg ha (hpay x i j)) (mul_nonneg hb (ih _))

theorem evaluation_mono_age (rule : Rule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpay : ∀ x i j, 0 ≤ G.reward x i j) (x : X) :
    Monotone (fun n => G.evaluation rule a b n x) := by
  have hstep (n : ℕ) (y : X) : G.evaluation rule a b n y ≤ G.evaluation rule a b (n+1) y := by
    induction n generalizing y with
    | zero => exact G.evaluation_nonneg rule ha hb hpay 1 y
    | succ n ih =>
      rw [evaluation_succ, evaluation_succ]
      exact G.bellman_mono rule a b hb ih y
  exact monotone_nat_of_le_succ (fun n => hstep n x)

end Game

end
end FiniteRange.Games
