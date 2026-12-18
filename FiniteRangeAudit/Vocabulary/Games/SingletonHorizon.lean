import FiniteRangeAudit.Vocabulary.Games.MoveLattice
import FiniteRangeAudit.Vocabulary.Games.SelfBoundingX15
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Filter.Finite
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.Maps.Proper.Basic

/- Copied verbatim from `FiniteRange/Games/SingletonHorizon.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! O2: reduce any tilted bounded game with a singleton Min action
set to the checked nonnegative active-player model by adding a
deterministic constant. The actual finite-horizon values differ by that
constant. The reflected game handles singleton Max. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

universe u v

variable {Ω : Type*} {I : Type u} {J : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def singletonShift (q : I → J → Site d) (j₀ : J) (M : ℝ) (p : Space d) : ℝ :=
  M+1+∑ i : I, |linearPotential p (q i j₀)|

def singletonPositiveField (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (j₀ : J) (M : ℝ) (p : Space d) : Ω → Site d → I → ℝ :=
  fun ω x i => g ω x i j₀-linearPotential p (q i j₀)+singletonShift q j₀ M p

end
end FiniteRange.Games
