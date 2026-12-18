import FiniteRange.Games.Assembly.ExponentialConclusion
import FiniteRange.Games.StrictOrientation

/-! G1(iii). Positive integer progress implies both compact exponential
bounds and convergence on one event for all slopes and all translates. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem oriented_convergence (q : I → J → Site d) (u : Site d)
    (hstep : ∀ i j, 1 ≤ integerDot u (q i j))
    {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
    (rule : Rule) :
    ∃ v, GameConvergence μ q g rule v D ∧ ExponentialDeviations q μ g rule v := by
  choose v K h using fun p : moveSpan q => strict_orientation_horizon q u hstep g hg p.val rule
  exact ⟨v,exponential_convergence q hg hD hb rule (fun p => (h p).2.2.1)⟩

end
end FiniteRange.Games
