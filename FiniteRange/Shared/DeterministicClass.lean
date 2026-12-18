import FiniteRange.Shared.StripSolutions
import FiniteRange.Shared.AffineMain
import FiniteRange.Shared.RadialBounds

/-! The class and well-posedness assumptions in the deterministic
zero-diffusion affine reduction. Time is always nonnegative. -/
open Set Filter MeasureTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} {H : Ω → Hamiltonian d} {S : Ω → Evolution d}
    {g : Space d → ℝ} {u : SpaceTime d → ℝ}

def GrowthFromTrace (u : SpaceTime d → ℝ) :=
  ∀ a > (0:ℝ), ∃ A ≥ (0:ℝ), ∀ t ≥ 0, ∀ x, |u (x,t)-u (x,0)| ≤ a+A*t

/-- The trace itself works as the uniformly continuous profile. -/
structure KStar (F : Hamiltonian d) (g : Space d → ℝ) (u : SpaceTime d → ℝ) : Prop where
  equation : IsViscositySolution F (positiveTime d) u
  trace : ∀ x, u (x,0) = g x
  cont : ∀ T ≥ 0, ContinuousOn u (closedStrip d T)
  growth : GrowthFromTrace u

theorem KStar.strip {F : Hamiltonian d} (h : KStar F g u) : StripSolution F g u := by
  refine ⟨h.equation,h.trace,h.cont,?_⟩
  intro T _
  obtain ⟨A,hA,hg⟩ := h.growth 1 one_pos
  refine ⟨1+A*T,?_⟩
  intro z hz
  rw [← h.trace]
  exact (hg z.2 hz.2.1 z.1).trans (by linarith [mul_le_mul_of_nonneg_left hz.2.2 hA])

structure KStarEvolution (F : Hamiltonian d) (E : Evolution d) : Prop where
  solves : ∀ g, UniformContinuous g → KStar F g (fun z => E z.2 g z.1)
  unique : ∀ g, UniformContinuous g → ∀ u, KStar F g u → ∀ x t, 0 ≤ t → u (x,t) = E t g x
  contraction : ∀ g f, UniformContinuous g → UniformContinuous f → ∀ e,
    (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |E t g x-E t f x| ≤ e
  planes : ∀ p, ∃ L ≥ (0:ℝ), ∀ t ≥ 0, SpatialLipschitz L (E t (plane p))

theorem CauchyFamily.kstar (hS : CauchyFamily H S) (X9 : ApproximationX9 d)
    (hm : UniformMomentumModulus H) (ω : Ω) : KStarEvolution (H ω) (S ω) := by
  refine ⟨?_,?_,hS.contraction ω,?_⟩
  · intro g hg
    have hs := strip_of_cauchy (hS.solves ω g hg)
    refine ⟨hs.equation,hs.trace,hs.cont,?_⟩
    intro a ha
    obtain ⟨A,hA,h⟩ := hS.trace_growth X9 ω g hg a ha
    refine ⟨A,hA,?_⟩
    intro t ht x
    change |S ω t g x-S ω 0 g x| ≤ _
    rw [(hS.semigroup ω).1 _ hg]
    exact h t ht x
  · exact fun _ hg _ hu => hS.strip_unique X9 hm ω hg hu.strip
  intro p
  obtain ⟨L,_,hL,_,hs,_⟩ := hS.bound _ (norm_nonneg p)
  exact ⟨L,hL,hs ω _ (plane_lipschitz le_rfl)⟩

def BoxLimit (v : ℝ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ) :=
  ∀ R T η : ℝ, 0 ≤ R → 0 ≤ T → 0 < η →
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x t, ‖x‖ ≤ R → 0 ≤ t → t ≤ T →
      |v ε (x,t)-u (x,t)| ≤ η

def PlaneLimits (E : Evolution d) (U : Space d → ℝ) :=
  ∀ p, BoxLimit (fun ε z => rescaledEvolution E ε z.2 (plane p) z.1)
    (fun z => plane p z.1 - z.2 * U p)

theorem CauchyFamily.planeLimits (hS : CauchyFamily H S) {U : Space d → ℝ} (ω : Ω)
    (hu : UniformAffineConvergence (S ω) U) : PlaneLimits (S ω) U :=
  fun p _ _ _ hR hT hη => rescaled_planes_uniform (hS.semigroup ω) hu
    (hS.plane_bound ω) p hR hT hη

end FiniteRange.HJ
