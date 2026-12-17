import Mathlib.Data.Real.Basic

namespace FiniteRange.HJ

/-- Decrease per unit time from an initial value to the evolved value. -/
noncomputable def decrease (t initial evolved : ℝ) : ℝ := (initial - evolved) / t

theorem recover_evolved {t : ℝ} (ht : 0 < t) (initial evolved : ℝ) :
    initial - t * decrease t initial evolved = evolved := by
  rw [decrease, mul_div_cancel₀ _ ht.ne', sub_sub_cancel]

end FiniteRange.HJ
