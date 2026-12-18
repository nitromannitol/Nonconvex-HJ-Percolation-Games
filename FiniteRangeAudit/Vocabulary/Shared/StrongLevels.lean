import FiniteRangeAudit.Vocabulary.Shared.Rapid
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/- Copied verbatim from `FiniteRange/Shared/StrongLevels.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! HJ §2.1 and the strong classes in Games §3. The time variable may be real
or discrete via the clock T. The two observations can differ for ball tests. -/
open Filter MeasureTheory Real Topology
namespace FiniteRange.Shared
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {F : Filter ι} [F.NeBot] {T : ι → ℝ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {l : ℕ}

def strong (hT : Tendsto T F atTop) (hl : l ≠ 0) : Rate F :=
  rapidRate ((logPower_tendsto hl).comp hT)

variable (hT : Tendsto T F atTop) (hl : l ≠ 0)

end
end FiniteRange.Shared
