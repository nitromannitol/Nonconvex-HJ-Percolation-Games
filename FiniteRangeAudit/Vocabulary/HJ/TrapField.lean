import FiniteRangeAudit.Vocabulary.HJ.TrapProfile
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/- Copied verbatim from `FiniteRange/HJ/TrapField.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory
open scoped ContDiff

variable {d : ℕ}

/-- A marked spatial point configuration, with integer types. The construction
uses only marks at least two. -/
abbrev TrapConfiguration (d : ℕ) := ℕ → Set (Space d)

end FiniteRange.HJ
