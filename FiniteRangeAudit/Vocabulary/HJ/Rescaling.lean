import FiniteRangeAudit.Vocabulary.HJ.Viscosity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Copied verbatim from `FiniteRange/HJ/Rescaling.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Scaling of the evolution and initial datum for the fast-variable equation. -/
def rescaledEvolution (S : Evolution d) (ε : ℝ) : Evolution d :=
  fun t g x => ε * S (t / ε) (fun y => g (ε • y) / ε) (ε⁻¹ • x)

/-- The common affine convergence property on proportional spatial balls. -/
def UniformAffineConvergence (S : Evolution d) (barH : Space d → ℝ) : Prop :=
  ∀ P J η : ℝ, 0 ≤ P → 0 ≤ J → 0 < η →
    ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t → ∀ x p : Space d,
      ‖x‖ ≤ J * t → ‖p‖ ≤ P → |affineDecrease S t x p - barH p| ≤ η

end FiniteRange.HJ
