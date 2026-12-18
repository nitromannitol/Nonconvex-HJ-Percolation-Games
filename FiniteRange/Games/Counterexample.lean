import FiniteRange.Games.Affine
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype

/-! ## C1: the four by eight array

Each site's two downward bond indicators determine its entire payoff vector.
No independence of the entries within that vector is needed.
-/

open Filter Topology
namespace FiniteRange.Games.Counterexample

noncomputable section

inductive Row
  | hold
  | search
  | descend (dir : Bool)
  deriving DecidableEq, Inhabited, Fintype

/-- The two downward replies and the upward search direction can be chosen
independently by Min. -/
abbrev Column := Bool × Bool × Bool

def Column.reply (j : Column) (i : Bool) : Bool :=
  if i then j.2.1 else j.2.2

variable {X : Type*} [AddCommGroup X]

/-- In parity-lattice basis coordinates the jumps u(true), u(false) are
the two upward diagonal directions. A column reply of true means stay. -/
def displacement (u : Bool → X) : Row → Column → X
  | .hold, _ => 0
  | .search, j => u j.1
  | .descend i, j => if j.reply i then 0 else -u i

/-- Independent downward bond indicators enter only at the departure site. -/
def payment (openBond : X → Bool → Bool) (x : X) : Row → Column → ℝ
  | .hold, _ => 1/2
  | .search, _ => 0
  | .descend i, j => if j.reply i then (if openBond x i then 1 else 1/2) else 1

def game (u : Bool → X) (openBond : X → Bool → Bool) : Game X Row Column :=
  latticeGame (displacement u) (payment openBond)

omit [AddCommGroup X] in
theorem payment_bounds (openBond : X → Bool → Bool) (x : X) (i : Row) (j : Column) :
    0 ≤ payment openBond x i j ∧ payment openBond x i j ≤ 1 := by
  cases i with
  | hold => norm_num [payment]
  | search => simp [payment]
  | descend dir =>
    cases h : j.reply dir <;> cases h' : openBond x dir <;> norm_num [payment, h, h']

/-- For any continuation and any current/continuation weights, one column
simultaneously minimizes every row. -/
theorem common_minimizing_column (u : Bool → X) (openBond : X → Bool → Bool)
    (x : X) (a b : ℝ) (f : X → ℝ) :
    ∃ j : Column, ∀ i : Row, ∀ j' : Column,
      a * (game u openBond).reward x i j + b * f ((game u openBond).next x i j) ≤
      a * (game u openBond).reward x i j' + b * f ((game u openBond).next x i j') := by
  let pay := fun i j => a * (game u openBond).reward x i j + b * f ((game u openBond).next x i j)
  let s := argmin (fun s : Bool => pay .search (s, false, false))
  let r₁ := argmin (fun r : Bool => pay (.descend true) (false, r, false))
  let r₂ := argmin (fun r : Bool => pay (.descend false) (false, false, r))
  refine ⟨(s,r₁,r₂), ?_⟩
  intro i j'
  cases i with
  | hold => rfl
  | search => exact argmin_le (fun s : Bool => pay .search (s, false, false)) j'.1
  | descend dir =>
    cases dir
    · exact argmin_le (fun r : Bool => pay (.descend false) (false, false, r)) j'.2.2
    · exact argmin_le (fun r : Bool => pay (.descend true) (false, r, false)) j'.2.1

theorem equal_fixed_order_bellman (u : Bool → X) (openBond : X → Bool → Bool)
    (a b : ℝ) (f : X → ℝ) (x : X) :
    (game u openBond).bellman .maxFirst a b f x =
    (game u openBond).bellman .minFirst a b f x := by
  let pay := fun i j => a * (game u openBond).reward x i j + b * f ((game u openBond).next x i j)
  obtain ⟨j, hj⟩ := common_minimizing_column u openBond x a b f
  change maxFirstValue pay = minFirstValue pay
  apply le_antisymm (maxFirstValue_le_minFirstValue _)
  apply le_trans (finiteMin_le (fun j => finiteMax (fun i => pay i j)) j)
  apply finiteMax_le
  intro i
  have hrow : pay i j = finiteMin (pay i) :=
    le_antisymm (le_finiteMin _ _ (hj i)) (finiteMin_le _ _)
  rw [hrow]
  exact le_finiteMax (fun i => finiteMin (pay i)) i

theorem equal_rule_bellman (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) (a b : ℝ) (f : X → ℝ) (x : X) :
    (game u openBond).bellman rule a b f x =
    (game u openBond).bellman .maxFirst a b f x := by
  cases rule with
  | maxFirst => rfl
  | minFirst => exact (equal_fixed_order_bellman u openBond a b f x).symm
  | fair =>
    change ((game u openBond).bellman .maxFirst a b f x +
      (game u openBond).bellman .minFirst a b f x) / 2 = _
    rw [← equal_fixed_order_bellman u openBond a b f x]
    ring

theorem equal_rule_evaluation (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) (a b : ℝ) (n : ℕ) (x : X) :
    (game u openBond).evaluation rule a b n x =
    (game u openBond).evaluation .maxFirst a b n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ, Game.evaluation_succ, funext ih, equal_rule_bellman]

theorem hold_lower (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) (x : X) :
    a/2 * weightMass b n ≤ (game u openBond).evaluation rule a b n x := by
  induction n with
  | zero => simp [weightMass]
  | succ n ih =>
    rw [Game.evaluation_succ, Game.bellman, weightMass]
    apply le_trans _ (row_le_matrixValue rule _ Row.hold)
    apply le_finiteMin
    intro j
    change a/2 * (1 + b * weightMass b n) ≤
      a * (1/2) + b * (game u openBond).evaluation rule a b n (x+0)
    rw [add_zero]
    calc
      _ = a * (1/2) + b * (a/2 * weightMass b n) := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left ih hb) _

theorem reward_abs_le_one (u : Bool → X) (openBond : X → Bool → Bool)
    (x : X) (i : Row) (j : Column) : |(game u openBond).reward x i j| ≤ 1 := by
  change |payment openBond x i j| ≤ 1
  rw [abs_of_nonneg (payment_bounds openBond x i j).1]
  exact (payment_bounds openBond x i j).2

theorem average_range (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) {n : ℕ} (hn : 0 < n) (x : X) :
    1/2 ≤ (game u openBond).average rule n x ∧
      (game u openBond).average rule n x ≤ 1 := by
  have hlow := hold_lower u openBond rule 1 1 zero_le_one n x
  rw [weightMass_one] at hlow
  have hu := (game u openBond).total_bound rule (reward_abs_le_one u openBond) n x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Game.average Game.total
  constructor
  · apply (le_div_iff₀ hn').mpr
    exact hlow
  · apply (div_le_iff₀ hn').mpr
    simpa only [Game.total, one_mul] using (le_abs_self _).trans hu

theorem discount_range (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) (x : X) :
    1/2 ≤ (game u openBond).discountValue rule rate x ∧
      (game u openBond).discountValue rule rate x ≤ 1 := by
  constructor
  · have hp : Tendsto (fun n : ℕ => (1-rate)^n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)
    have hlim : Tendsto (fun n : ℕ => (1-(1-rate)^n) / 2) Filter.atTop (nhds (1/2)) := by
      have hc : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (nhds 1) := tendsto_const_nhds
      simpa using (hc.sub hp).div_const 2
    apply le_of_tendsto_of_tendsto' hlim
      ((game u openBond).discount_tendsto rule hr hr' zero_le_one (reward_abs_le_one u openBond) x)
    intro n
    have hlow := hold_lower u openBond rule rate (1-rate) (sub_nonneg.mpr hr') n x
    unfold Game.discountTrunc
    rwa [show rate / 2 * weightMass (1-rate) n = (rate * weightMass (1-rate) n) / 2 by ring,
      weightMass_discount] at hlow
  · exact (le_abs_self _).trans ((game u openBond).discountValue_bound rule hr hr'
      zero_le_one (reward_abs_le_one u openBond) x)

/-- Equality of the infinite discounted values in all three rules follows
from equality of the actual truncated strategic values. -/
theorem equal_rule_discount (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) (rate : ℝ) (x : X) :
    (game u openBond).discountValue rule rate x =
    (game u openBond).discountValue .maxFirst rate x := by
  unfold Game.discountValue Game.discountTrunc
  congr 1
  funext n
  exact equal_rule_evaluation u openBond rule rate (1-rate) n x

end
end FiniteRange.Games.Counterexample
