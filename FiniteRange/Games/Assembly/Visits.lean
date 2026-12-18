import FiniteRange.Games.Assembly.RankOneVisit
import FiniteRange.Games.Assembly.HigherRank

/-! G1(i) for all positive ranks. X6 is used only in rank one,
on the countable collection of canonical integer-line laws. -/
open MeasureTheory
namespace FiniteRange.Games
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem visit_convergence (q : I→J→Site d)
    {g : Ω→PayoffField (Site d) I J} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D)
    (rule : Rule) (hr : 0 < Module.finrank ℝ (moveSpan q))
    {C : ℝ} (hC : 0≤C) (hf : LinearVisits q rule C)
    (hX6 : ∀ h : Module.finrank ℝ (moveSpan q)=1, ∀ origin,
      X6Pointwise (μ.map (lineField q (rankOneCoordinates q h) origin g))) :
    ∃ v, GameConvergence μ q g rule v D ∧ StrongDeviations μ q g rule v := by
  by_cases h : Module.finrank ℝ (moveSpan q)=1
  · exact visit_rank_one q hg hD hb rule h (hX6 h) hC hf
  exact visit_higher_rank q hg hD hb rule (by omega) hC hf

end FiniteRange.Games
