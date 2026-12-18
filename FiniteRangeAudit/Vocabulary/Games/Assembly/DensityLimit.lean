import FiniteRangeAudit.Vocabulary.Games.Assembly.GameConclusion
import FiniteRangeAudit.Vocabulary.Games.Assembly.LatticeOrders
import FiniteRangeAudit.Vocabulary.Games.BernoulliBenchmark
import FiniteRangeAudit.Vocabulary.Games.SeparatedRank
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Monotone

/- Copied verbatim from `FiniteRange/Games/Assembly/DensityLimit.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G3 and G4. Coupling in the density parameter on the two
parity classes. Each fixed rule and tilt retains its own limit. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def DensityConclusion (μ : Measure Ω) (q : Bool → Bool → Site 2)
    (g : ℝ → Ω → PayoffField (Site 2) Bool Bool) (v : Rule → ℝ → Space 2 → ℝ) :=
  (∀ rule p, Monotone (fun θ => v rule θ p)) ∧
  (∀ rule θ, v rule θ 0 ∈ Icc (0:ℝ) 1) ∧
  (∀ rule θ p r, |v rule θ p-v rule θ r|≤Real.sqrt 2*dist p r) ∧
  (∀ rule θ, StrongDeviations μ q (g θ) rule (fun p => v rule θ p.val)) ∧
  ∀ᵐ ω ∂μ, ∀ rule θ (A : ℕ) (K : Set (Space 2)), IsCompact K → ∀ ε>0,
    (∀ᶠ n : ℕ in atTop, ∀ x : Site 2, dist (embed x) 0≤A*n → ∀ p∈K,
      |(sampleGame q (g θ) ω p).average rule n x-v rule θ p|<ε) ∧
    (∀ᶠ t : ℝ in atTop, ∀ x : Site 2, dist (embed x) 0≤A*t → ∀ p∈K,
      |(sampleGame q (g θ) ω p).discountValue rule (1/t) x-v rule θ p|<ε)

end
end FiniteRange.Games
