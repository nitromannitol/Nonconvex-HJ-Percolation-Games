import FiniteRangeAudit.Vocabulary.HJ.CauchyEvolution
import FiniteRangeAudit.Vocabulary.HJ.ConeComparison
import FiniteRangeAudit.Vocabulary.Shared.AffineTheorem
import FiniteRangeAudit.Vocabulary.Shared.RadialBounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence

/- Copied verbatim from `FiniteRange/Shared/DeterministicClass.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! The class and well-posedness assumptions in the deterministic
zero-diffusion affine reduction. Time is always nonnegative. -/
open Set Filter MeasureTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} {H : Ω → Hamiltonian d} {S : Ω → Evolution d}
    {g : Space d → ℝ} {u : SpaceTime d → ℝ}

def GrowthFromTrace (u : SpaceTime d → ℝ) :=
  ∀ a > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ t ≥ 0, ∀ x, |u (x,t)-u (x,0)| ≤ a+A*t

def BoxLimit (v : ℝ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ) :=
  ∀ R T η : ℝ, 0 ≤ R → 0 ≤ T → 0 < η →
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x t, ‖x‖ ≤ R → 0 ≤ t → t ≤ T →
      |v ε (x,t)-u (x,t)| ≤ η

def PlaneLimits (E : Evolution d) (U : Space d → ℝ) :=
  ∀ p, BoxLimit (fun ε z => rescaledEvolution E ε z.2 (plane p) z.1)
    (fun z => plane p z.1 - z.2 * U p)

end FiniteRange.HJ
