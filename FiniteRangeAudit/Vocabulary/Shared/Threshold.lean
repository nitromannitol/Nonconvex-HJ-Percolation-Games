import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith

/- Copied verbatim from `FiniteRange/Shared/Threshold.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Strict tails and thresholds (HJ A0/A1 and Games H2).
The filter will encode the chosen rate of decay of exceptional probabilities. -/

open Filter Set
namespace FiniteRange.Shared
noncomputable section

variable {α : Type*} {F : Filter α} {X Y : α → ℝ} {a b c : ℝ}

def upper (F : Filter α) (X : α → ℝ) : ℝ := sInf {u | ∀ᶠ i in F, X i ≤ u}

def lower (F : Filter α) (X : α → ℝ) : ℝ := sSup {u | ∀ᶠ i in F, u ≤ X i}

variable [F.NeBot]

end
end FiniteRange.Shared
