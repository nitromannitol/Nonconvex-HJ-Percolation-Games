import FiniteRange.Games.Assembly.LatticeModel
import FiniteRange.Games.Assembly.StrongSiteGap
import FiniteRange.Games.Assembly.Escape
import FiniteRange.Games.FiniteConeEscape
import FiniteRange.Games.VisitSymbol

/-! G1(i) and (ii). Verify the escape condition on each translate. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
local instance (priority := 2000) : MetricSpace ↥(moveGroup q) := moveGroupMetric q
local instance (priority := 2000) : PseudoMetricSpace ↥(moveGroup q) :=
  (moveGroupMetric q).toPseudoMetricSpace
local instance (priority := 2000) : Dist ↥(moveGroup q) := moveGroupDist q

theorem visit_gap [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
    (rule : Rule) (origin : Site d)
    (hf : (∀ z∈moveGroup q, ∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule 0 z C) ∨
      (∀ z∈moveGroup q, ∃ C, (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule 0 z C))
    (r : TailKind) :
    (onTranslate q hg hD hb rule origin).GapBound (moveGroupPosition q) r := by
  intro A _ _
  obtain ⟨R,_,hr⟩ := visit_symbol_bounded q _ rule hf A
  exact ⟨R,fun p hp _ => (hr p.val p.property hp).le⟩

theorem separated_gap (u v : Site d) (hne : ∀ i j, separatedMoves u v i j ≠ 0)
    {g : Ω → PayoffField (Site d) Bool Bool} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D)
    (hb : ∀ i j, ‖embed (separatedMoves u v i j)‖ ≤ D)
    (rule : Rule) (origin : Site d) (i : ℕ) :
    (onTranslate (separatedMoves u v) hg hD hb rule origin).GapBound
      (moveGroupPosition (separatedMoves u v)) (.strong i) := by
  intro A ε he
  obtain ⟨R,C,c,_,hC,hc,ht⟩ := separated_escape_tail u v hne g hg.measurable hg.stationary
    hg.finiteRange rule hg.bound_nonneg hg.bounded A (ε:=ε/3) (by positivity)
  refine ⟨R,?_⟩
  intro p hp hgap
  by_contra! hR
  obtain ⟨a,ha⟩ := ht p.val p.property hR.le hp
  have hs := (onTranslate (separatedMoves u v) hg hD hb rule origin).strong_site_gap
    (moveGroupPosition _) (moveGroup_separated _) (onTranslate_pay _ hg hD hb rule origin)
    i p (ε:=ε/3) (a:=a) hC hc (by
      intro n hn
      simp only [onTranslate_mean,AddSubgroup.coe_zero,add_zero]
      exact ha n hn origin)
  linarith only [he,hs,hgap]

end
end FiniteRange.Games
