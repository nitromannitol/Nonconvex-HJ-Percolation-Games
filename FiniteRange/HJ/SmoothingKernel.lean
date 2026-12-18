import FiniteRange.HJ.Definitions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section

namespace FiniteRange.HJ

open MeasureTheory
open scoped ContDiff

/-- A smooth probability kernel on an arbitrarily small momentum ball. -/
structure MomentumKernel (d : ℕ) (ε : ℝ) where
  φ : Space d → ℝ
  smooth : ContDiff ℝ ∞ φ
  nonnegative : ∀ x, 0 ≤ φ x
  compact : HasCompactSupport φ
  outside : ∀ x, ε ≤ ‖x‖ → φ x=0
  mass : ∫ x, φ x=1

/-- The probability-kernel existence statement from X9, in the exact
finite-dimensional form used for momentum regularization. -/
def KernelX9 (d : ℕ) : Prop := ∀ ε > (0:ℝ), Nonempty (MomentumKernel d ε)

end FiniteRange.HJ
