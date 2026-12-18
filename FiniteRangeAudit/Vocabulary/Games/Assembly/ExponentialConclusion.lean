import FiniteRangeAudit.Vocabulary.Games.Assembly.ExponentialBoxes
import FiniteRangeAudit.Vocabulary.Games.Assembly.GameConclusion
import FiniteRangeAudit.Vocabulary.Games.Assembly.LatticeOrders
import Mathlib.Topology.Order.Lattice

/- Copied verbatim from `FiniteRange/Games/Assembly/ExponentialConclusion.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! O3. Pass from fixed-tilt concentration to the simultaneous
horizon and discount statements with compact exponential tails. -/
open MeasureTheory
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule)

def ExponentialDeviations (μ : Measure Ω) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (v : moveSpan q → ℝ) :=
  ∀ (x : Site d) (Q : Set (moveSpan q)), IsCompact Q →
    let G := fun ω (p : Q) => translateGame q x g ω p.val
    let h := fun p : Q => v p.val
    ExponentialHorizon G rule 0 h μ ∧ ExponentialDiscount G rule 0 h μ

end
end FiniteRange.Games
