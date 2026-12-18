import FiniteRangeAudit.Vocabulary.Games.CounterLaw
import FiniteRangeAudit.Vocabulary.Games.Crossing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/- Copied verbatim from `FiniteRange/Games/CrossingLaw.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! C3–C4: translation and reflection of the actual Bernoulli bond law
and of the oriented rectangle crossing events. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

def verticalProb (p : unitInterval) (left right bottom top : ℤ) : ℝ :=
  (bondLaw PlaneSite p).real {ω | VerticalCross ω left right bottom top}

def horizontalProb (p : unitInterval) (left right bottom top : ℤ) (dir : Bool) : ℝ :=
  (bondLaw PlaneSite p).real {ω | HorizontalCross ω left right bottom top dir}

end
end FiniteRange.Games.Counterexample
