import FiniteRangeAudit.Vocabulary.Shared.DeterministicClass

/- Copied verbatim from `FiniteRange/Shared/Homogenization.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Deterministic affine reduction and Theorem 1.1. The named external
input is the zero-diffusion Lipschitz-plane case; all statements about
random fields and the common event are derived here. -/
open Set MeasureTheory Filter
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {d : ℕ} {Ω : Type*} {H : Ω → Hamiltonian d} {S : Ω → Evolution d}

def EffectiveSolution (U : Space d → ℝ) (g : Space d → ℝ) (u : SpaceTime d → ℝ) :=
  IsCauchySolution (fun p _ => U p) g u ∧
    ∀ v, IsCauchySolution (fun p _ => U p) g v → ∀ x t, 0 ≤ t → v (x,t) = u (x,t)

def Homogenizes (E : Evolution d) (U : Space d → ℝ) :=
  ∀ g, UniformContinuous g → ∃ u, EffectiveSolution U g u ∧
    BoxLimit (fun ε z => rescaledEvolution E ε z.2 g z.1) u

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

end FiniteRange.HJ
