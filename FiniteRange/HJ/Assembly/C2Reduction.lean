import FiniteRange.Shared.MainNoApprox
import FiniteRange.HJ.TestSmoothing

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

theorem IsViscositySolution.c2 (h : IsViscositySolution F (positiveTime d) u) : C2Equation F u :=
  ⟨h.1,c1_subsolution_implies_c2 h.2.1,c1_supersolution_implies_c2 h.2.2⟩

theorem C2Equation.firstOrder (h : C2Equation F u) (X9 : TestSmoothingX9 d)
    (hF : Continuous (Function.uncurry F)) : IsViscositySolution F (positiveTime d) u := by
  have hd : IsOpen (positiveTime d) := isOpen_univ.prod isOpen_Ioi
  exact ⟨h.1,c2_subsolution_implies_c1 X9 hF hd h.2.1,c2_supersolution_implies_c1 X9 hF hd h.2.2⟩

theorem first_order_reduction (X9 : TestSmoothingX9 d) (X10 : C2ReductionX10 d) :
    AffineReductionX10 d := by
  intro F E U hF hm hr he hs hu hg hl g huc
  have h₂ : C2Evolution F E := by
    refine ⟨?_,?_,he.contraction,he.planes⟩
    · intro f hf
      have h := he.solves f hf
      exact ⟨h.equation.c2,h.trace,h.cont,h.growth⟩
    intro f hf v hv
    exact he.unique f hf v ⟨hv.equation.firstOrder X9 hF,hv.trace,hv.cont,hv.growth⟩
  obtain ⟨u,hsu,huniq,hu'⟩ := X10 F E U hF hm hr h₂
    (fun ε hε f hf => ⟨(hs ε hε f hf).1.c2,(hs ε hε f hf).2⟩) hu hg hl g huc
  exact ⟨u,⟨⟨hsu.1.firstOrder X9 (hu.comp continuous_fst),hsu.2⟩,
    fun v hv => huniq v ⟨hv.1.c2,hv.2⟩⟩,hu'⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {H : Ω → Hamiltonian d}
theorem homogenization_c2 (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : TestSmoothingX9 d) (X10 : C2ReductionX10 d)
    (hd : 2 ≤ d) (hf : StandingHypotheses μ H) :
    ∃ (U : Space d → ℝ) (F : Ω → Evolution d), Continuous U ∧
      AffineConclusion μ F U ∧ ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (F ω) ∧
        (∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (F ω) ε)) ∧
        UniformAffineConvergence (F ω) U ∧ Homogenizes (F ω) U :=
  homogenization_main X1 X2 X3 (first_order_reduction X9 X10) hd hf

end FiniteRange.HJ
