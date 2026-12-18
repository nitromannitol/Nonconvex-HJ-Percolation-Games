import FiniteRangeAudit.Vocabulary.HJ.Viscosity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Copied verbatim from `FiniteRange/HJ/ConeComparison.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ
open scoped NNReal

open Filter Set
open scoped Topology

variable {d : ℕ}

def openCone (x : Space d) (T M : ℝ) : Set (SpaceTime d) :=
  {z | 0 < z.2 ∧ z.2 < T ∧ ‖z.1 - x‖ < M * (T - z.2)}

def closedCone (x : Space d) (T M : ℝ) : Set (SpaceTime d) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ T ∧ ‖z.1 - x‖ ≤ M * (T - z.2)}

/-- X3, Bardi--Capuzzo-Dolcetta III, Theorem 3.12, specialized to closed
backward cones in dimension d and the momentum and spatial moduli stated
in EXTERNAL.md. This is an explicit external theorem parameter. -/
def ConeComparisonX3 (d : ℕ) : Prop :=
  ∀ (H : Hamiltonian d) (x : Space d) (T M : ℝ), 0 < T → 0 < M →
    ContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.closedBall x (M * T)) →
    (∀ y ∈ Metric.closedBall x (M * T), ∀ p q, |H p y - H q y| ≤ M * ‖p - q‖) →
    (∃ θ : Modulus, ∀ y ∈ Metric.closedBall x (M * T),
      ∀ z ∈ Metric.closedBall x (M * T), ∀ p,
        |H p y - H p z| ≤ θ ‖y - z‖ + θ (‖p‖ * ‖y - z‖)) →
    ∀ u w : SpaceTime d → ℝ,
      ContinuousOn u (closedCone x T M) → ContinuousOn w (closedCone x T M) →
      IsSubsolution H (openCone x T M) u → IsSupersolution H (openCone x T M) w →
      (∀ y ∈ Metric.closedBall x (M * T), u (y, 0) ≤ w (y, 0)) →
      ∀ z ∈ openCone x T M, u z ≤ w z

end FiniteRange.HJ
