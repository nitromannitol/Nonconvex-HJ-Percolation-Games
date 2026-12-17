import Mathlib.Data.Real.Basic

namespace FiniteRange.Games

/-- Weight of turn k + 1 for discount parameter λ. -/
def discountWeight (rate : ℝ) (k : ℕ) : ℝ := rate * (1 - rate) ^ k

theorem discountWeight_nonneg {rate : ℝ} (h : 0 ≤ rate) (h' : rate ≤ 1) (k : ℕ) :
    0 ≤ discountWeight rate k :=
  mul_nonneg h (pow_nonneg (sub_nonneg.mpr h') _)

end FiniteRange.Games
