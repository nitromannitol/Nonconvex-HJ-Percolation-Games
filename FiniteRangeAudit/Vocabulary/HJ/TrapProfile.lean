import FiniteRangeAudit.Vocabulary.HJ.Definitions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Copied verbatim from `FiniteRange/HJ/TrapProfile.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Filter
open scoped Topology ContDiff

/-- A smooth, two-periodic oscillator with flat zero and one plateaux near
the even and odd integers, respectively. This is a concrete choice of the
function F in C1. -/
def trapOscillator (r : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.cos (r * Real.pi))

end FiniteRange.HJ
