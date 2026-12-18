import FiniteRange.Games.Affine

/-! ## S1, S4: two independent sign directions and zero moves -/

namespace FiniteRange.Games

noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem matrixValue_separable (rule : Rule) (f : I → ℝ) (g : J → ℝ) :
    matrixValue rule (fun i j => f i+g j) = finiteMax f + finiteMin g := by
  have hmin (i : I) : finiteMin (fun j => f i+g j) = f i+finiteMin g := by
    have h := finiteMin_affine 1 (f i) zero_le_one g
    simpa only [one_mul, add_comm] using h
  have hmax (j : J) : finiteMax (fun i => f i+g j) = finiteMax f+g j := by
    simpa only [one_mul] using finiteMax_affine 1 (g j) zero_le_one f
  have h₁ : maxFirstValue (fun i j => f i+g j) = finiteMax f+finiteMin g := by
    unfold maxFirstValue
    simp only [hmin]
    simpa only [one_mul] using finiteMax_affine 1 (finiteMin g) zero_le_one f
  have h₂ : minFirstValue (fun i j => f i+g j) = finiteMax f+finiteMin g := by
    unfold minFirstValue
    simp only [hmax]
    simpa only [one_mul, add_comm] using finiteMin_affine 1 (finiteMax f) zero_le_one g
  cases rule <;> simp only [matrixValue,h₁,h₂]
  ring

/-- A signed choice, with true for +, false for -. -/
def signed {X : Type*} [Neg X] (w : X) (s : Bool) : X := if s then w else -w

theorem finiteMax_signed (r : ℝ) : finiteMax (signed r) = |r| := by
  apply le_antisymm
  · apply finiteMax_le
    intro i
    cases i
    · exact neg_le_abs r
    · exact le_abs_self r
  · rw [abs_eq_max_neg]
    exact max_le (le_finiteMax (signed r) true) (le_finiteMax (signed r) false)

theorem finiteMin_signed (r : ℝ) : finiteMin (signed r) = -|r| := by
  have he : (fun i => -signed r i) = signed (-r) := by
    funext i
    cases i <;> simp [signed]
  have h := finiteMax_signed (-r)
  rw [← he, finiteMax_neg, abs_neg] at h
  linarith

section Separated

variable {X : Type*} [AddCommGroup X]

def separatedMoves (u v : X) (i j : Bool) : X := signed u i + signed v j

/-- The symbol for separate sign choices is independent of announcement order. -/
theorem separated_symbol (u v : X) (p : X →+ ℝ) (rule : Rule) :
    matrixValue rule (fun i j => -p (separatedMoves u v i j)) =
      |p u|-|p v| := by
  have hfun : (fun i j => -p (separatedMoves u v i j)) =
      (fun i j => signed (-p u) i+signed (-p v) j) := by
    funext i j
    cases i <;> cases j <;> simp [separatedMoves,signed,map_add] <;> ring
  rw [hfun, matrixValue_separable, finiteMax_signed, finiteMin_signed, abs_neg, abs_neg]
  ring

/-- Min commits to j and Max commits to the opposite sign of i. The two
bounds share the entry (-i,j), exactly as in equation e:pair. -/
theorem separated_pair_bounds (u v : X) (g : X → Bool → Bool → ℝ)
    (rule : Rule) {M : ℝ} (hg : ∀ x i j, |g x i j| ≤ M)
    (i j : Bool) (f : X → ℝ) (x : X) :
    min (-M + f (x-separatedMoves u v i j))
      (g x (!i) j + f (x+separatedMoves u v (!i) j)) ≤
      (latticeGame (separatedMoves u v) g).T rule f x ∧
    (latticeGame (separatedMoves u v) g).T rule f x ≤
      max (M + f (x+separatedMoves u v i j))
        (g x (!i) j + f (x+separatedMoves u v (!i) j)) := by
  let pay := fun i j => g x i j + f (x+separatedMoves u v i j)
  have hneg : separatedMoves u v (!i) (!j) = -separatedMoves u v i j := by
    cases i <;> cases j <;> simp [separatedMoves,signed] <;> abel
  constructor
  · simp only [Game.T, Game.bellman, latticeGame, one_mul]
    change _ ≤ matrixValue rule pay
    apply le_trans _ (row_le_matrixValue rule pay (!i))
    apply le_finiteMin
    intro j'
    have h : j' = j ∨ j' = !j := by cases j <;> cases j' <;> simp
    rcases h with h | h
    · subst j'
      exact min_le_right _ _
    · subst j'
      unfold pay
      rw [hneg, ← sub_eq_add_neg]
      exact (min_le_left _ _).trans (add_le_add_left (abs_le.mp (hg x (!i) (!j))).1 _)
  · simp only [Game.T, Game.bellman, latticeGame, one_mul]
    change matrixValue rule pay ≤ _
    apply le_trans (matrixValue_le_column rule pay j)
    apply finiteMax_le
    intro i'
    have hi : i' = i ∨ i' = !i := by cases i <;> cases i' <;> simp
    rcases hi with h | h
    · subst i'
      exact (add_le_add_left (abs_le.mp (hg x i j)).2 _).trans (le_max_left _ _)
    · subst i'
      exact le_max_right _ _

end Separated

namespace Game

variable {X : Type*} (G : Game X I J)

/-- At rank zero the normalized horizon is the one-turn value even in a
random field, since every move stays at the departure site. -/
theorem zeroMove_evaluation (rule : Rule) (a b : ℝ) {n : ℕ} (x : X)
    (hstay : ∀ i j, G.next x i j = x) (ha : 0 ≤ a) :
    G.evaluation rule a b n x = a * weightMass b n * matrixValue rule (G.reward x) := by
  induction n with
  | zero => simp [weightMass]
  | succ n ih =>
    rw [evaluation_succ,bellman]
    have he : (fun i j => a * G.reward x i j + b*G.evaluation rule a b n (G.next x i j)) =
      (fun i j => a * G.reward x i j + b*(a*weightMass b n*matrixValue rule (G.reward x))) := by
      funext i j
      rw [hstay,ih]
    rw [he,matrixValue_affine rule a _ ha,weightMass]
    ring

theorem zeroMove_average (rule : Rule) {n : ℕ} (hn : 0 < n) (x : X)
    (hstay : ∀ i j, G.next x i j = x) :
    G.average rule n x = matrixValue rule (G.reward x) := by
  unfold average total
  rw [G.zeroMove_evaluation rule 1 1 x hstay zero_le_one,weightMass_one,one_mul]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Game
end
end FiniteRange.Games
