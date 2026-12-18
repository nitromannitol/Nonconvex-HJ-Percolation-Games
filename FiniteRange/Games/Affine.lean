import FiniteRange.Games.Discount
import Mathlib.Algebra.Group.Hom.Basic

/-! ## S1, H2: affine conjugacy and lattice specialization -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

namespace Game

variable (G : Game X I J)

/-- Subtract the increment of an affine potential from the payment.
For a translation-invariant move and linear potential this is exactly
the paper's tilt `-p · q(i,j)`. -/
def tilt (ell : X → ℝ) : Game X I J where
  reward x i j := G.reward x i j - (ell (G.next x i j) - ell x)
  next := G.next

/-- Dual operator acting on the Hamilton–Jacobi side of affine evolution. -/
def S (rule : Rule) (f : X → ℝ) (x : X) : ℝ :=
  -G.T rule (fun y => -f y) x

theorem dual_tilt (rule : Rule) (ell f : X → ℝ) (x : X) :
    G.S rule (fun y => ell y + f y) x =
      ell x - (G.tilt ell).T rule (fun y => -f y) x := by
  change -matrixValue rule (fun i j => 1 * G.reward x i j + 1 * -(ell (G.next x i j) + f (G.next x i j))) = _
  have hentry : (fun i j => 1 * G.reward x i j + 1 * -(ell (G.next x i j) + f (G.next x i j))) =
      (fun i j => 1 * (G.tilt ell).reward x i j + 1 * -(f ((G.tilt ell).next x i j)) + -ell x) := by
    funext i j
    simp only [tilt]
    ring
  rw [hentry, matrixValue_add_const]
  change -((G.tilt ell).T rule (fun y => -f y) x + -ell x) = _
  ring

theorem dual_iterate_affine (rule : Rule) (ell : X → ℝ) (n : ℕ) (x : X) :
    (G.S rule)^[n] ell x = ell x - (G.tilt ell).total rule n x := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    rw [Function.iterate_succ_apply', funext ih]
    have h := G.dual_tilt rule ell (fun y => -(G.tilt ell).total rule n y) x
    simp only [neg_neg, ← sub_eq_add_neg] at h
    exact h

theorem affine_evolution (rule : Rule) (ell : X → ℝ) {n : ℕ} (hn : 0 < n) (x : X) :
    (G.S rule)^[n] ell x = ell x - (n : ℝ) * (G.tilt ell).average rule n x := by
  rw [G.dual_iterate_affine]
  unfold average
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_div_cancel₀ _ hn']

theorem S_apply_iterate (rule : Rule) (f : X → ℝ) (n : ℕ) (x : X) :
    (G.S rule)^[n] f x = -(G.T rule)^[n] (fun y => -f y) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih]
    simp only [S, neg_neg]

theorem S_iterate_local_le [PseudoMetricSpace X] (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {f g : X → ℝ} (n : ℕ) (x : X)
    (h : ∀ y, dist y x ≤ D * n → f y ≤ g y) :
    (G.S rule)^[n] f x ≤ (G.S rule)^[n] g x := by
  rw [G.S_apply_iterate, G.S_apply_iterate]
  apply neg_le_neg
  exact G.iterate_local_le rule 1 1 zero_le_one hD n x (fun y hy => neg_le_neg (h y hy))

theorem S_iterate_add_const (rule : Rule) (f : X → ℝ) (c : ℝ) (n : ℕ) (x : X) :
    (G.S rule)^[n] (fun y => f y + c) x = (G.S rule)^[n] f x + c := by
  rw [G.S_apply_iterate, G.S_apply_iterate]
  have h := G.iterate_add_const rule 1 1 (fun y => -f y) (-c) n x
  simp only [one_pow, one_mul] at h
  rw [show (fun y => -(f y + c)) = (fun y => -f y + -c) by
    funext y
    ring]
  rw [show (G.T rule)^[n] (fun y => -f y + -c) x =
    (G.T rule)^[n] (fun y => -f y) x + -c from h]
  ring

/-- The local plane comparison (paper equation e:plane), expressed for any
explicit lower and upper bounds on the terminal perturbation in the ball. -/
theorem plane_comparison [PseudoMetricSpace X] (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D) (ell f : X → ℝ)
    (k : ℕ) (x : X) (L U : ℝ)
    (h : ∀ y, dist y x ≤ D * k → L ≤ f y - ell y ∧ f y - ell y ≤ U) :
    L ≤ (G.S rule)^[k] f x - ell x + (G.tilt ell).total rule k x ∧
      (G.S rule)^[k] f x - ell x + (G.tilt ell).total rule k x ≤ U := by
  have h₁ := G.S_iterate_local_le rule hD (f := fun y => ell y + L) (g := f) k x
    (fun y hy => by linarith [(h y hy).1])
  have h₂ := G.S_iterate_local_le rule hD (f := f) (g := fun y => ell y + U) k x
    (fun y hy => by linarith [(h y hy).2])
  rw [G.S_iterate_add_const] at h₁ h₂
  rw [G.dual_iterate_affine rule ell k x] at h₁ h₂
  exact ⟨by linarith, by linarith⟩

end Game

/-- The fixed move array model on an additive site lattice. -/
def latticeGame [Add X] (q : I → J → X) (g : X → I → J → ℝ) : Game X I J :=
  ⟨g, fun x i j => x + q i j⟩

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
/-- In the lattice model the increment of a linear potential is independent
of the current site. -/
theorem latticeGame_tilt_reward [AddGroup X] (q : I → J → X) (g : X → I → J → ℝ)
    (p : X →+ ℝ) (x : X) (i : I) (j : J) :
    ((latticeGame q g).tilt p).reward x i j = g x i j - p (q i j) := by
  simp [latticeGame, Game.tilt, map_add]

end
end FiniteRange.Games
