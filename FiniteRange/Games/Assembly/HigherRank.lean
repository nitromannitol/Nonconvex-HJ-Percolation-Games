import FiniteRange.Games.Assembly.StrongConclusion
import FiniteRange.Games.SeparatedRank

/-! G1. Exact visits in rank at least two and independent separate
signs give all fixed-tolerance strong bounds without external inputs. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem visit_higher_rank (q : I → J → Site d)
    {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
    (rule : Rule) (hr : 1 < Module.finrank ℝ (moveSpan q))
    {C : ℝ} (hC : 0 ≤ C) (hf : LinearVisits q rule C) :
    ∃ h, GameConvergence μ q g rule h D ∧ StrongDeviations μ q g rule h :=
  all_equal_convergence q (visit_levels_equal q hg hD hb rule hr hC hf)

theorem separate_signs (u v : Site d) (hlin : LinearIndependent ℝ (separatedAxes u v))
    {g : Ω → PayoffField (Site d) Bool Bool} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D)
    (hb : ∀ i j, ‖embed (separatedMoves u v i j)‖ ≤ D) (rule : Rule) :
    ∃ h, GameConvergence μ (separatedMoves u v) g rule h D ∧
      StrongDeviations μ (separatedMoves u v) g rule h := by
  have hr := separated_move_rank u v hlin
  rw [← Module.finrank_eq_rank] at hr
  apply all_equal_convergence _ (hg:=hg) (hD:=hD) (hb:=hb)
  exact separated_levels_equal u v (separated_moves_ne_zero u v hlin) hg hD hb rule
    (by exact_mod_cast hr)

end
end FiniteRange.Games
