import FiniteRange.Games.Assembly.LineStrongLaw
import FiniteRange.Games.Assembly.LineCoordinateVisit
import FiniteRange.Games.Assembly.StrongSiteGap
import FiniteRange.Games.Assembly.StrongConclusion

/-! G1(i) on a line. The coordinate limit itself is only needed at
one site in each translate. Its strong bounds collapse all pairs of
thresholds, so the common-level theorem applies in ambient coordinates. -/
open MeasureTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I→J→Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω→PayoffField (Site d) I J} {M D C : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D)
  (rule : Rule)

include hg hD hb in
theorem visit_line_powers (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (hX6 : X6Pointwise (μ.map (lineField q e origin g))) (hC : 0≤C) (hv : LinearVisits q rule C) :
    ∃ h : ℝ→ℝ, ∀ i, LineBoxPower μ (lineMoves q e) (lineField q e origin g) rule h i := by
  obtain ⟨D',hD',hm⟩ := lineMoves_integer_bound q e hD hb
  obtain ⟨s,hc,hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  have ht (p : ℝ) (_ : p∈s) : orientedLineTest μ (lineMoves q e) (lineField q e origin g) rule p := by
    obtain ⟨C',hC',ho⟩ := line_coordinate_visit_order q e origin hg hD hb rule hC hv hm p
    exact Or.inl ⟨1,le_rfl,True,fun _ h => (h trivial).elim,C',hC',ho⟩
  obtain ⟨v,_,_,hp⟩ := finite_range_line_convergence (lineMoves q e) (lineField q e origin g)
    (lineField_measurable q e origin g hg.measurable)
    (lineField_stationary q e origin g hg.measurable hg.stationary)
    (lineField_finiteRange q e origin g hg.finiteRange) hg.bound_nonneg
    (lineField_bounded q e origin g hg.bounded) hX6 hD' hm rule s hd hc ht
  exact ⟨v,fun i => (hp i).1⟩

theorem visit_line_equal (e : ℤ ≃+ moveGroup q)
    (hX6 : ∀ origin, X6Pointwise (μ.map (lineField q e origin g)))
    (hC : 0≤C) (hv : LinearVisits q rule C) : AllEqual q hg hD hb rule := by
  intro origin i
  obtain ⟨h,hp⟩ := visit_line_powers q hg hD hb rule e origin (hX6 origin) hC hv
  let m := onTranslate q hg hD hb rule origin
  let pos := moveGroupPosition q
  let R := (TailKind.strong i).horizons
  have hpay := onTranslate_pay q hg hD hb rule origin
  funext p
  let s := lineCoefficient q e p.val
  let P := projectedPotential pos p
  have ht (ε : ℝ) (he : 0<ε) : ∀ᶠ z in R.good μ, |m.point P z-h s|≤ε := by
    rw [R.eventually_pair μ]
    apply R.mono _ (hp i 1 (|s|+1) ε one_pos (by positivity) he)
    refine Eventually.of_forall fun n => measureReal_mono ?_
    intro ω hw hgood
    apply hw
    have hh : |(lineTilt (lineMoves q e) (lineField q e origin g ω) s).average rule n 0-h s|≤ε :=
      hgood 0 s (by simp) (by linarith)
    have heq : m.point P (n,ω) = (lineTilt (lineMoves q e) (lineField q e origin g ω) s).average rule n 0 := by
      change (onTranslate q hg hD hb rule origin).mean (projectedPotential (moveGroupPosition q) p)
        n 0 ω = _
      rw [onTranslate_mean,show s=lineCoefficient q e p.val by rfl,lineTilt_coordinate_average_ambient,
        map_zero]
    rwa [heq]
  have hbound := m.point_tail P hpay R
  change m.level pos (.strong i) p = m.floorLevel pos (.strong i) p
  rw [← m.strong_level (moveGroup_separated q) pos hpay,← m.strong_floor pos (moveGroup_separated q) hpay]
  apply le_antisymm _ (m.site_order pos hpay (.strong i) p).2.1
  by_contra! hlt
  let δ := (m.siteUpper pos (.strong i) p - m.siteLower pos (.strong i) p)/3
  have hd : 0<δ := by dsimp [δ]; exact div_pos (sub_pos.mpr hlt) (by norm_num)
  have hu : m.siteUpper pos (.strong i) p ≤ h s+δ :=
    hbound.upper_le ((ht δ hd).mono fun _ hz => by linarith only [(abs_le.mp hz).2])
  have hl : h s-δ ≤ m.siteLower pos (.strong i) p :=
    hbound.le_lower ((ht δ hd).mono fun _ hz => by linarith only [(abs_le.mp hz).1])
  dsimp [δ] at hu hl
  linarith only [hu,hl,hlt]

include hg hD hb in
theorem visit_rank_one (hr : Module.finrank ℝ (moveSpan q)=1)
    (hX6 : ∀ origin, X6Pointwise (μ.map (lineField q (rankOneCoordinates q hr) origin g)))
    (hC : 0≤C) (hv : LinearVisits q rule C) :
    ∃ v, GameConvergence μ q g rule v D ∧ StrongDeviations μ q g rule v :=
  all_equal_convergence q (visit_line_equal q hg hD hb rule (rankOneCoordinates q hr) hX6 hC hv)

end
end FiniteRange.Games
