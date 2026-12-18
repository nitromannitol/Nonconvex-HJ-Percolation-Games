import FiniteRange.Shared.DeterministicClass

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

/-- X10, Davini–Kosygina Theorem 3.1 with zero diffusion, written with
the equivalent first-order viscosity tests. The initial data may grow
at infinity. No stationarity, randomness or conclusion about thresholds
is included in this hypothesis. -/
def AffineReductionX10 (d : ℕ) : Prop :=
  ∀ (F : Hamiltonian d) (E : Evolution d) (U : Space d → ℝ),
    Continuous (Function.uncurry F) →
    UniformMomentumModulus (fun _ : Unit => F) → RadialBounds F →
    KStarEvolution F E → (∀ ε > 0, SolvesCauchy (rescaledHamiltonian F ε) (rescaledEvolution E ε)) →
    Continuous U → (∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p) →
    PlaneLimits E U → Homogenizes E U

theorem deterministic_homogenization (X9 : ApproximationX9 d) (X10 : AffineReductionX10 d)
    (h : CauchyFamily H S) (hc : ∀ ω, Continuous (Function.uncurry (H ω)))
    (hm : UniformMomentumModulus H) (hcoer : UniformCoercivity H)
    (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A) (U : Space d → ℝ) (hu : Continuous U)
    (hg : ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p)
    (ω : Ω) (hl : UniformAffineConvergence (S ω) U) : Homogenizes (S ω) U := by
  apply X10 (H ω) _ _ (hc ω) _ (radial_bounds hcoer hb ω) (h.kstar X9 hm ω)
    (fun ε hε => scaledCauchySolution (h.solves ω) hε) hu hg (h.planeLimits ω hl)
  intro P hP
  obtain ⟨θp,θx,hp,hx⟩ := hm P hP
  exact ⟨θp,θx,fun _ => hp ω,fun _ => hx ω⟩

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A single event is taken before quantifying over the uniformly continuous
data and the scales. The same event works for the affine convergence. -/
theorem homogenization (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : ApproximationX9 d) (X10 : AffineReductionX10 d)
    (hd : 2 ≤ d) (hf : StandingHypotheses μ H) :
    ∃ (U : Space d → ℝ) (F : Ω → Evolution d), Continuous U ∧
      AffineConclusion μ F U ∧ ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (F ω) ∧
        (∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (F ω) ε)) ∧
        UniformAffineConvergence (F ω) U ∧ Homogenizes (F ω) U := by
  obtain ⟨G,F,U,_,hG,hb,hF,ha,he⟩ := affine_main X1 X2 X3 X9 hd hf
  have hu : Continuous U := by
    rw [← (ha.levels _ one_ne_zero).1]
    exact ((hF.data.law X3 hG.randomField hG.regularity hG.stationary).levels one_ne_zero).1
  refine ⟨U,F,hu,ha,?_⟩
  filter_upwards [he] with ω hω
  exact ⟨hω.1,hω.2.2,hω.2.1,deterministic_homogenization X9 X10 hF hG.randomField.2
    hG.regularity.modulus hG.coercivity hb U hu ha.coercive ω hω.2.1⟩

end FiniteRange.HJ
