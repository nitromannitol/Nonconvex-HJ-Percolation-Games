import Mathlib.Data.Real.Basic

/- Copied verbatim from `FiniteRange/HJ/Decrease.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

namespace FiniteRange.HJ

/-- Decrease per unit time from an initial value to the evolved value. -/
noncomputable def decrease (t initial evolved : ℝ) : ℝ := (initial - evolved) / t

end FiniteRange.HJ
