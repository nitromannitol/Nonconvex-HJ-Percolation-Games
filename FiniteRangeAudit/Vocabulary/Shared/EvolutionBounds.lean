import FiniteRangeAudit.Vocabulary.Shared.AffineLaw

/- Copied verbatim from `FiniteRange/Shared/EvolutionBounds.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Passage from the deterministic slope and time estimates to the probability
bounds for affine evolution. -/
open MeasureTheory Filter Set Topology
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d l : ℕ} {S : Ω → Evolution d}

noncomputable def affineField (S : Ω → Evolution d) : Observation d Ω :=
  fun p t x ω => affineDecrease (S ω) t x p

end FiniteRange.HJ
