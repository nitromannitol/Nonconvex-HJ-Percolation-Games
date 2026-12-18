import FiniteRangeAudit.Vocabulary.HJ.Viscosity
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LiminfLimsup

/- Copied verbatim from `FiniteRange/HJ/Perron.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology

variable {d : ℕ}

/-- Upper and lower semicontinuous envelopes on an open domain use the
ordinary neighborhood filter within that domain. -/
def upperEnvelope (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  Filter.limsup u (𝓝[D] z)

def lowerEnvelope (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  Filter.liminf u (𝓝[D] z)

/-- The upper semicontinuous subsolution competitors of the Perron family. -/
def PerronCandidate (H : Hamiltonian d) (D : Set (SpaceTime d))
    (lo hi v : SpaceTime d → ℝ) : Prop :=
  IsSubsolution H D v ∧ ∀ z ∈ D, lo z ≤ v z ∧ v z ≤ hi z

/-- Supremum of the competitors, point by point. -/
def perronEnvelope (H : Hamiltonian d) (D : Set (SpaceTime d))
    (lo hi : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  sSup {a : ℝ | ∃ v : SpaceTime d → ℝ, PerronCandidate H D lo hi v ∧ v z = a}

/-- X1, the authorized Perron theorem applied to r+H(p,x), in its
upper-semicontinuous competitor form from EXTERNAL.md. The lower and upper
envelopes of the supremum satisfy the opposite viscosity inequalities. -/
def PerronX1 (d : ℕ) : Prop :=
  ∀ (H : Hamiltonian d) (D : Set (SpaceTime d)) (lo hi : SpaceTime d → ℝ),
    IsOpen D → Continuous (Function.uncurry H) →
    ContinuousOn lo D → ContinuousOn hi D →
    IsSubsolution H D lo → IsSupersolution H D hi →
    (∀ z ∈ D, lo z ≤ hi z) →
    IsSubsolution H D (upperEnvelope D (perronEnvelope H D lo hi)) ∧
    IsSupersolution H D (lowerEnvelope D (perronEnvelope H D lo hi))

end FiniteRange.HJ
