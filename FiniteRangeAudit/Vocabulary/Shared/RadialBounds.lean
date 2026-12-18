import FiniteRangeAudit.Vocabulary.HJ.Definitions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/- Copied verbatim from `FiniteRange/Shared/RadialBounds.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! The radial growth hypothesis for the zero diffusion reduction. -/
open Filter Topology Finset
namespace FiniteRange.HJ

def RadialBounds {d : ℕ} (H : Hamiltonian d) :=
  ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ Monotone f ∧ Monotone g ∧
    Tendsto f atTop atTop ∧ Tendsto g atTop atTop ∧
    ∀ p x, f ‖p‖ ≤ H p x ∧ H p x ≤ g ‖p‖

variable {Ω : Type*} {d : ℕ} {H : Ω → Hamiltonian d}

end FiniteRange.HJ
