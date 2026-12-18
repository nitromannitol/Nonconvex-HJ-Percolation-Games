import FiniteRangeAudit.Vocabulary.HJ.TestSmoothing
import FiniteRangeAudit.Vocabulary.Shared.Homogenization

/- Copied verbatim from `FiniteRange/HJ/Assembly/C2Reduction.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! The deterministic reduction with the C² convention on both sides.
Only X9's uniform local smoothing of C¹ jets is required for the conversion. -/
open Set MeasureTheory
namespace FiniteRange.HJ
variable {d : ℕ} {F : Hamiltonian d} {g : Space d → ℝ} {u : SpaceTime d → ℝ}

def C2Equation (F : Hamiltonian d) (u : SpaceTime d → ℝ) :=
  ContinuousOn u (positiveTime d) ∧ IsC2Subsolution F (positiveTime d) u ∧
    IsC2Supersolution F (positiveTime d) u

def C2Cauchy (F : Hamiltonian d) (g : Space d → ℝ) (u : SpaceTime d → ℝ) :=
  C2Equation F u ∧ (∀ x, u (x,0) = g x) ∧
    ∀ T ≥ 0, UniformContinuousOn u (closedStrip d T)

structure C2Class (F : Hamiltonian d) (g : Space d → ℝ) (u : SpaceTime d → ℝ) : Prop where
  equation : C2Equation F u
  trace : ∀ x, u (x,0) = g x
  cont : ∀ T ≥ 0, ContinuousOn u (closedStrip d T)
  growth : GrowthFromTrace u

structure C2Evolution (F : Hamiltonian d) (E : Evolution d) : Prop where
  solves : ∀ g, UniformContinuous g → C2Class F g (fun z => E z.2 g z.1)
  unique : ∀ g, UniformContinuous g → ∀ u, C2Class F g u → ∀ x t, 0 ≤ t → u (x,t) = E t g x
  contraction : ∀ g f, UniformContinuous g → UniformContinuous f → ∀ e,
    (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |E t g x-E t f x| ≤ e
  planes : ∀ p, ∃ L ≥ (0:ℝ), ∀ t ≥ 0, SpatialLipschitz L (E t (plane p))

def C2ReductionX10 (d : ℕ) : Prop :=
  ∀ (F : Hamiltonian d) (E : Evolution d) (U : Space d → ℝ),
    Continuous (Function.uncurry F) →
    UniformMomentumModulus (fun _ : Unit => F) → RadialBounds F →
    C2Evolution F E →
    (∀ ε > 0, ∀ g, UniformContinuous g →
      C2Cauchy (rescaledHamiltonian F ε) g (fun z => rescaledEvolution E ε z.2 g z.1)) →
    Continuous U → (∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p) →
    PlaneLimits E U →
    ∀ g, UniformContinuous g → ∃ u, C2Cauchy (fun p _ => U p) g u ∧
      (∀ v, C2Cauchy (fun p _ => U p) g v → ∀ x t, 0 ≤ t → v (x,t) = u (x,t)) ∧
      BoxLimit (fun ε z => rescaledEvolution E ε z.2 g z.1) u

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Ω → Hamiltonian d}

end FiniteRange.HJ
