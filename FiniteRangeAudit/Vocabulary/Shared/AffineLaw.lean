import FiniteRangeAudit.Vocabulary.HJ.Rescaling
import FiniteRangeAudit.Vocabulary.Shared.StrongLevels
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/- Copied verbatim from `FiniteRange/Shared/AffineLaw.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Applying A0/A1 to affine decreases. The estimates in this file are
deterministic reductions from D8 and single-site stationarity from D3.
They also apply to the reflected process, without coercivity. -/
open Filter Set MeasureTheory Topology
namespace FiniteRange.Shared
noncomputable section
variable {d l : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
local notation "V" => EuclideanSpace ℝ (Fin d)

abbrev Observation (d : ℕ) (Ω : Type*) := EuclideanSpace ℝ (Fin d) →
  ℝ → EuclideanSpace ℝ (Fin d) → Ω → ℝ

def origin (X : Observation d Ω) (p : V) (z : ℝ × Ω) := X p z.1 0 z.2

def levelU (hl : l ≠ 0) (X : Observation d Ω) (p : V) :=
  upper ((strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl).good μ) (origin X p)

def levelV (hl : l ≠ 0) (X : Observation d Ω) (p : V) :=
  lower ((strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl).good μ) (origin X p)

variable {μ} {X : Observation d Ω}

end
end FiniteRange.Shared
