import FiniteRange.Games.Discount

/-! ## S2: comparison using exact visits

The auxiliary game pays one at each turn before the first visit to the
target, and zero thereafter. Min minimizes its total and Max maximizes
it. Thus its finite value is the optimal worst-case truncated expected
hitting time, with the same observed order and the same public coins.
-/

open Filter Topology
namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def visitGame (target : X) : Game X I J where
  reward x _ _ := if x = target then 0 else 1
  next x i j := if x = target then target else G.next x i j

def hitCost (rule : Rule) (target : X) (n : ℕ) (x : X) : ℝ :=
  (G.visitGame target).total rule n x

@[simp] theorem hitCost_zero (rule : Rule) (target x : X) : G.hitCost rule target 0 x = 0 := rfl

@[simp] theorem hitCost_at_target (rule : Rule) (target : X) (n : ℕ) :
    G.hitCost rule target n target = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (G.visitGame target).bellman rule 1 1
      (fun x => G.hitCost rule target n x) target = 0
    simp [bellman, visitGame, ih]

theorem hitCost_succ (rule : Rule) {target x : X} (hx : x ≠ target) (n : ℕ) :
    G.hitCost rule target (n+1) x =
      1 + matrixValue rule (fun i j => G.hitCost rule target n (G.next x i j)) := by
  change (G.visitGame target).bellman rule 1 1
    (fun y => G.hitCost rule target n y) x = _
  simp only [bellman, visitGame, hx, if_false, mul_one, one_mul]
  rw [show (fun i j => 1 + G.hitCost rule target n (G.next x i j)) =
    (fun i j => G.hitCost rule target n (G.next x i j) + 1) from
    funext fun _ => funext fun _ => add_comm _ _]
  rw [matrixValue_add_const, add_comm]

theorem hitCost_nonneg (rule : Rule) (target x : X) (n : ℕ) :
    0 ≤ G.hitCost rule target n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    by_cases hx : x = target
    · subst x
      simp
    · rw [G.hitCost_succ rule hx]
      have h := matrixValue_mono rule (f := fun (_ : I) (_ : J) => 0)
        (fun i j => ih (G.next x i j))
      rw [matrixValue_const] at h
      linarith

/-- Any upper bound on all truncated hit-cost values is sufficient for
the steering comparison, in particular the bound supplied by a single
visiting policy with finite worst-case expected time. -/
def MinVisitBound (rule : Rule) (x y : X) (J₀ : ℝ) : Prop :=
  ∀ n, G.hitCost rule y n x ≤ J₀

/-- The exact finite comparison with the truncated expected hitting cost. -/
theorem total_steer_min (rule : Rule) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (target : X) (n : ℕ) (x : X) :
    G.total rule n x ≤ G.total rule n target + 2*M*G.hitCost rule target n x := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    by_cases hx : x = target
    · subst x
      simp
    · rw [G.hitCost_succ rule hx]
      have hage := (abs_le.mp (G.total_age_bound rule hpay n 1 target)).1
      have hprev : G.total rule n target ≤ G.total rule (n+1) target + M := by
        simp only [Nat.cast_one, mul_one] at hage
        linarith
      change matrixValue rule (fun i j => 1*G.reward x i j + 1*G.total rule n (G.next x i j)) ≤ _
      simp only [one_mul]
      have hmono : matrixValue rule (fun i j => G.reward x i j + G.total rule n (G.next x i j)) ≤
          matrixValue rule (fun i j => 2*M*G.hitCost rule target n (G.next x i j) +
            (M+G.total rule n target)) := by
        apply matrixValue_mono
        intro i j
        linarith [(abs_le.mp (hpay x i j)).2, ih (G.next x i j)]
      rw [matrixValue_affine rule (2*M) (M+G.total rule n target) (by positivity)] at hmono
      linarith

theorem total_steer_min_of_visit (rule : Rule) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x y : X) (J₀ : ℝ)
    (hvisit : G.MinVisitBound rule x y J₀) (n : ℕ) :
    G.total rule n x - G.total rule n y ≤ 2*M*J₀ := by
  have h := G.total_steer_min rule hM hpay y n x
  have hb := mul_le_mul_of_nonneg_left (hvisit n) (by positivity : 0 ≤ 2*M)
  linarith

/-- Max forcing a visit is Min forcing the same visit in the reflected
game. The resulting inequality has the opposite spatial sign. -/
theorem total_steer_max_of_visit (rule : Rule) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x y : X) (J₀ : ℝ)
    (hvisit : G.reflect.MinVisitBound rule.reflect x y J₀) (n : ℕ) :
    G.total rule n y - G.total rule n x ≤ 2*M*J₀ := by
  have hr : ∀ x j i, |G.reflect.reward x j i| ≤ M := by
    intro x j i
    simpa only [reflect, abs_neg] using hpay x i j
  have h := G.reflect.total_steer_min_of_visit rule.reflect hM hr x y J₀ hvisit n
  unfold total at h ⊢
  rw [G.evaluation_reflect, G.evaluation_reflect] at h
  linarith

/-- Discounted comparison up to a truncated visit. A residual tail of
mass (1-rate)^n covers the case where the target has not yet been reached.
The proof uses the actual infinite game's fixed point. -/
theorem discount_steer_min_trunc (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (target : X) (n : ℕ) (x : X) :
    G.discountValue rule rate x ≤ G.discountValue rule rate target +
      2*M*rate*G.hitCost rule target n x + 2*M*(1-rate)^n := by
  have hf := G.discountValue_fixedPoint rule hr hr' hM hpay
  have hb := G.discountValue_bound rule hr hr' hM hpay
  have hs : 0 ≤ 1-rate := sub_nonneg.mpr hr'
  induction n generalizing x with
  | zero =>
    simp only [hitCost_zero, mul_zero, add_zero, pow_zero, mul_one]
    linarith [(abs_le.mp (hb x)).2,(abs_le.mp (hb target)).1]
  | succ n ih =>
    by_cases hx : x = target
    · subst x
      simp only [hitCost_at_target, mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (pow_nonneg hs _))
    · rw [G.hitCost_succ rule hx]
      have hxv := congrFun hf x
      have hmono : G.bellman rule rate (1-rate) (G.discountValue rule rate) x ≤
          matrixValue rule (fun i j =>
            ((1-rate)*(2*M*rate))*G.hitCost rule target n (G.next x i j) +
              (rate*M+(1-rate)*(G.discountValue rule rate target+2*M*(1-rate)^n))) := by
        unfold bellman
        apply matrixValue_mono
        intro i j
        have hreward := mul_le_mul_of_nonneg_left (abs_le.mp (hpay x i j)).2 hr.le
        have hcontinue := mul_le_mul_of_nonneg_left (ih (G.next x i j)) hs
        linarith only [hreward, hcontinue]
      rw [matrixValue_affine rule _ _ (mul_nonneg hs (by positivity)), hxv] at hmono
      have hn : 0 ≤ matrixValue rule (fun i j => G.hitCost rule target n (G.next x i j)) := by
        have h := matrixValue_mono rule (f := fun (_ : I) (_ : J) => 0)
          (fun i j => G.hitCost_nonneg rule target (G.next x i j) n)
        rwa [matrixValue_const] at h
      have hd := (abs_le.mp (hb target)).1
      have hlose := mul_le_mul_of_nonneg_left hd hr.le
      have hcoeff := mul_nonneg hr.le (mul_nonneg (by positivity : 0 ≤ 2*M*rate) hn)
      rw [pow_succ]
      nlinarith only [hmono, hlose, hcoeff]

theorem discount_steer_min_of_visit (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (x y : X) (J₀ : ℝ) (hvisit : G.MinVisitBound rule x y J₀) :
    G.discountValue rule rate x - G.discountValue rule rate y ≤ 2*M*rate*J₀ := by
  have ht : Tendsto (fun n : ℕ => 2*M*rate*J₀+2*M*(1-rate)^n) Filter.atTop
      (nhds (2*M*rate*J₀)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr')
      (by linarith : 1-rate < 1)).const_mul (2*M)).const_add (2*M*rate*J₀)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds ht
  intro n
  have h := G.discount_steer_min_trunc rule hr hr' hM hpay y n x
  have hc := mul_le_mul_of_nonneg_left (hvisit n) (by positivity : 0 ≤ 2*M*rate)
  linarith

end Game
end
end FiniteRange.Games
