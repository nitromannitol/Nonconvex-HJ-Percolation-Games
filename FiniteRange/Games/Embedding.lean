import FiniteRange.Games.CounterStrategies
import Mathlib.Data.Fintype.Sum

/-! ## C6: padding the move table with the remaining coordinate steps

The extra row is dominated on every old column. An extra column duplicates
one fixed old column on the old rows. Both announcement orders are preserved
separately for every continuation, before taking the coin average.
-/

namespace FiniteRange.Games

noncomputable section

variable {I J K : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype K]

/-- Pad a payoff matrix with one row and additional columns. -/
def padMatrix (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ) :
    Option I → J ⊕ K → ℝ
  | none, j => extra j
  | some i, .inl j => pay i j
  | some i, .inr _ => pay i anchor

omit [Fintype I] [Nonempty I] in
theorem padded_oldRow_min (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ) (i : I) :
    finiteMin (padMatrix pay anchor extra (some i)) = finiteMin (pay i) := by
  apply le_antisymm
  · exact finiteMin_le (padMatrix pay anchor extra (some i)) (.inl (argmin (pay i)))
  · apply le_finiteMin
    intro j
    cases j with
    | inl j => exact finiteMin_le (pay i) j
    | inr _ => exact finiteMin_le (pay i) anchor

theorem padMatrix_maxFirst (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ)
    (hold : I) (hdom : ∀ j, extra (.inl j) ≤ pay hold j) :
    maxFirstValue (padMatrix pay anchor extra) = maxFirstValue pay := by
  apply le_antisymm
  · apply finiteMax_le
    intro i
    cases i with
    | none =>
      have h := finiteMin_le (padMatrix pay anchor extra none) (.inl (argmin (pay hold)))
      exact h.trans ((hdom _).trans (le_finiteMax (fun i => finiteMin (pay i)) hold))
    | some i =>
      rw [padded_oldRow_min]
      exact le_finiteMax (fun i => finiteMin (pay i)) i
  · apply finiteMax_le
    intro i
    rw [← padded_oldRow_min pay anchor extra i]
    exact le_finiteMax (fun i => finiteMin (padMatrix pay anchor extra i)) (some i)

omit [Fintype J] [Nonempty J] [Fintype K] in
theorem padded_oldColumn_max (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ)
    (hold : I) (hdom : ∀ j, extra (.inl j) ≤ pay hold j) (j : J) :
    finiteMax (fun i => padMatrix pay anchor extra i (.inl j)) = finiteMax (fun i => pay i j) := by
  apply le_antisymm
  · apply finiteMax_le
    intro i
    cases i with
    | none => exact (hdom j).trans (le_finiteMax (fun i => pay i j) hold)
    | some i => exact le_finiteMax (fun i => pay i j) i
  · apply finiteMax_le
    intro i
    exact le_finiteMax (fun i => padMatrix pay anchor extra i (.inl j)) (some i)

theorem padMatrix_minFirst (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ)
    (hold : I) (hdom : ∀ j, extra (.inl j) ≤ pay hold j) :
    minFirstValue (padMatrix pay anchor extra) = minFirstValue pay := by
  apply le_antisymm
  · let j := argmin (fun j => finiteMax (fun i => pay i j))
    have h := finiteMin_le (fun j => finiteMax (fun i => padMatrix pay anchor extra i j)) (.inl j)
    rwa [padded_oldColumn_max pay anchor extra hold hdom] at h
  · apply le_finiteMin
    intro j
    cases j with
    | inl j =>
      rw [padded_oldColumn_max pay anchor extra hold hdom]
      exact finiteMin_le (fun j => finiteMax (fun i => pay i j)) j
    | inr k =>
      apply le_trans (finiteMin_le (fun j => finiteMax (fun i => pay i j)) anchor)
      apply finiteMax_le
      intro i
      exact le_finiteMax (fun i => padMatrix pay anchor extra i (.inr k)) (some i)

theorem padMatrix_value (pay : I → J → ℝ) (anchor : J) (extra : J ⊕ K → ℝ)
    (hold : I) (hdom : ∀ j, extra (.inl j) ≤ pay hold j) (rule : Rule) :
    matrixValue rule (padMatrix pay anchor extra) = matrixValue rule pay := by
  cases rule <;> simp only [matrixValue, padMatrix_maxFirst pay anchor extra hold hdom,
    padMatrix_minFirst pay anchor extra hold hdom]

namespace Game

variable {X : Type*} (G : Game X I J)

/-- The old game is embedded in a larger array. On the new row, old columns
stay and new columns take prescribed extra steps; all new-row payments are
zero. -/
def pad (anchor : J) (extraNext : X → K → X) : Game X (Option I) (J ⊕ K) where
  reward x i j := match i, j with
    | none, _ => 0
    | some i, .inl j => G.reward x i j
    | some i, .inr _ => G.reward x i anchor
  next x i j := match i, j with
    | none, .inl _ => x
    | none, .inr k => extraNext x k
    | some i, .inl j => G.next x i j
    | some i, .inr _ => G.next x i anchor

theorem pad_bellman (anchor : J) (extraNext : X → K → X) (hold : I)
    (hhold : ∀ x j, G.next x hold j = x ∧ 0 ≤ G.reward x hold j)
    (rule : Rule) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (f : X → ℝ) (x : X) :
    (G.pad anchor extraNext).bellman rule a b f x = G.bellman rule a b f x := by
  let pay := fun i j => a * G.reward x i j + b * f (G.next x i j)
  let extra : J ⊕ K → ℝ := fun j => a * (G.pad anchor extraNext).reward x none j +
      b * f ((G.pad anchor extraNext).next x none j)
  have hdom : ∀ j, extra (.inl j) ≤ pay hold j := by
    intro j
    change a*0 + b*f x ≤ a*G.reward x hold j + b*f (G.next x hold j)
    rw [(hhold x j).1, mul_zero, zero_add]
    exact le_add_of_nonneg_left (mul_nonneg ha (hhold x j).2)
  have hmatrix : (fun i j => a * (G.pad anchor extraNext).reward x i j +
      b * f ((G.pad anchor extraNext).next x i j)) = padMatrix pay anchor extra := by
    funext i j
    cases i <;> cases j <;> rfl
  unfold bellman
  rw [hmatrix]
  exact padMatrix_value pay anchor extra hold hdom rule

theorem pad_evaluation (anchor : J) (extraNext : X → K → X) (hold : I)
    (hhold : ∀ x j, G.next x hold j = x ∧ 0 ≤ G.reward x hold j)
    (rule : Rule) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (n : ℕ) (x : X) :
    (G.pad anchor extraNext).evaluation rule a b n x = G.evaluation rule a b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [evaluation_succ, evaluation_succ, funext ih]
    exact G.pad_bellman anchor extraNext hold hhold rule ha b _ x

theorem pad_discountValue (anchor : J) (extraNext : X → K → X) (hold : I)
    (hhold : ∀ x j, G.next x hold j = x ∧ 0 ≤ G.reward x hold j)
    (rule : Rule) {rate : ℝ} (hr : 0 ≤ rate) (x : X) :
    (G.pad anchor extraNext).discountValue rule rate x = G.discountValue rule rate x := by
  unfold discountValue discountTrunc
  congr 1
  funext n
  exact G.pad_evaluation anchor extraNext hold hhold rule hr (1-rate) n x

end Game

namespace Counterexample

variable {X : Type*} [AddCommGroup X]

theorem game_hold (u : Bool → X) (openBond : X → Bool → Bool) (x : X) (j : Column) :
    (game u openBond).next x Row.hold j = x ∧ 0 ≤ (game u openBond).reward x Row.hold j := by
  change x + 0 = x ∧ 0 ≤ (1/2:ℝ)
  exact ⟨add_zero x, by norm_num⟩

/-- In basis coordinates the planar move array contains both signs of each
of its two basis directions. -/
theorem signed_planar_steps (u : Bool → X) (i : Bool) :
    (∃ row : Row, ∃ col : Column, displacement u row col = u i) ∧
    (∃ row : Row, ∃ col : Column, displacement u row col = -u i) := by
  constructor
  · exact ⟨.search, (i,false,false), rfl⟩
  · cases i
    · exact ⟨.descend false, (false,false,false), rfl⟩
    · exact ⟨.descend true, (false,false,false), rfl⟩

omit [Fintype K] in
/-- All extra signed coordinate steps are added on the new row and columns. -/
theorem padded_extra_steps (u : Bool → X) (openBond : X → Bool → Bool)
    (extra : K → X) (k : K) (x : X) :
    ((game u openBond).pad (false,false,false) (fun x k => x+extra k)).next x none (.inr k) =
      x + extra k := rfl

end Counterexample
end
end FiniteRange.Games
