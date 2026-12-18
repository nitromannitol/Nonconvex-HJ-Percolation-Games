import FiniteRangeAudit.Vocabulary.HJ.TrapProfile
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Copied verbatim from `FiniteRange/HJ/TrapScales.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Filter MeasureTheory
open scoped Topology

/-- A concrete choice of the rapidly increasing radii in H2.
It starts at m=0, so its restriction to m≥2 has the required R₂≥2. -/
def trapScale (m : ℕ) : ℝ := (2 : ℝ) ^ (4 ^ m : ℕ)

def trapTime (m : ℕ) : ℝ := trapScale m ^ 3

end FiniteRange.HJ
