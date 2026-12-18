import FiniteRangeAudit.Vocabulary.HJ.Perron
import FiniteRangeAudit.Vocabulary.HJ.RandomField
import FiniteRangeAudit.Vocabulary.Shared.EvolutionBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/- Copied verbatim from `FiniteRange/Shared/AffineTheorem.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G0, G8 and G9. Construct the deterministic effective function and derive
the estimates at every order, including the one event for all affine data.
Only the original lower barriers are used to establish growth. -/
open MeasureTheory Filter
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

structure AffineConclusion (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Evolution d)
    (U : Space d → ℝ) : Prop where
  levels : ∀ n, ∀ hn : n ≠ 0, levelU μ hn (affineField S) = U ∧ levelV μ hn (affineField S) = U
  lipschitz : ∀ P ≥ (1:ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
    |U p - U q| ≤ M * dist p q
  coercive : ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p
  fixed : ∀ n : ℕ, n ≠ 0 → ∀ P J η A : ℝ, 0 ≤ J → 0 < η → 0 < A →
    ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real {ω | ∃ x p : Space d, ‖x‖ ≤ J*t ∧ ‖p‖ ≤ P ∧
      η < |affineDecrease (S ω) t x p - U p|} ≤ Real.exp (-A * Real.log t ^ n)
  later : ∀ n : ℕ, n ≠ 0 → ∀ P J ν η A : ℝ, 0 ≤ J → 0 ≤ ν → 0 < η → 0 < A →
    ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real {ω | ∃ u ≥ t, ∃ x p : Space d, ‖x‖ ≤ J*u^ν ∧ ‖p‖ ≤ P ∧
      η < |affineDecrease (S ω) u x p - U p|} ≤ Real.exp (-A * Real.log t ^ n)
  common : ∀ᵐ ω ∂μ, UniformAffineConvergence (S ω) U

end FiniteRange.HJ
