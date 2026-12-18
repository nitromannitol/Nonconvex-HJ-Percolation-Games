import FiniteRange.Games.Assembly.ExteriorPoint
import FiniteRange.Games.Assembly.LevelPair
import FiniteRange.Games.Assembly.BoundaryHull

/-! H9. A common exterior estimate on a closed ball of slopes, with
the weak exponent selected after the finite net for both signs. -/
open MeasureTheory Filter Real Set Metric Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
  {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
include hdist hM h

theorem compact_exterior_upper (r : TailKind) {Q : Set E} (hQ : IsCompact Q)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ z in r.horizons.good μ, ∀ p ∈ Q, ∀ t x,
      0 < t → ExteriorAt r ν z.1 t x →
        m.mean (projectedPotential pos p) t x z.2 ≤ m.level pos r p+ε := by
  let δ := ε/(4*m.D)
  have hD := m.pos
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨F,hF⟩ := hQ.elim_finite_subcover (fun q : E => ball q δ) (fun _ => isOpen_ball)
    (fun q _ => mem_iUnion.mpr ⟨q,mem_ball_self hδ⟩)
  have htest := (eventually_all_finset F).mpr
    (fun q _ => m.exterior_upper pos hdist hM h q r (half_pos he))
  filter_upwards [htest] with ν hv
  filter_upwards [(eventually_all_finset F).mpr hv] with z hz p hp t x ht hx
  obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (hF hp)
  have hl := m.level_lip pos hdist h r q p
  rw [dist_comm q p] at hl
  have hc : m.D*dist p q ≤ ε/4 := by
    refine (mul_le_mul_of_nonneg_left (mem_ball.mp hpq).le hD.le).trans_eq ?_
    unfold δ
    field_simp
  have hh := (abs_le.mp (m.mean_lip pos hdist p q ht x z.2)).2
  linarith only [hl,hc,hh,hz q hq t x hx]

theorem exterior_good [FiniteDimensional ℝ E] (r : TailKind) (p : E) (A : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ z in r.horizons.good μ,
      BoundaryExteriorGood (m.game z.2) m.rule pos (m.level pos r) (m.floorLevel pos r)
        p 0 A ε (r.start ν z.1) (exp (3*r.length ν z.1)) := by
  have h₁ := m.compact_exterior_upper pos hdist hM h r (isCompact_closedBall p A) he
  have h₂ := m.reverse.compact_exterior_upper pos hdist hM (m.reverse_pay h)
    r (isCompact_closedBall (-p) A) he
  filter_upwards [h₁,h₂] with ν hu hl
  filter_upwards [hu,hl] with z hU hV q x t hq ht hcut hx
  have hmem : q ∈ closedBall p A := by rwa [mem_closedBall,dist_eq_norm]
  have hneg : -q ∈ closedBall (-p) A := by rwa [mem_closedBall,dist_neg_neg,dist_eq_norm]
  have hlo := hV (-q) hneg t x ht ⟨hcut,hx⟩
  rw [m.reverse_mean,neg_neg] at hlo
  refine ⟨?_,hU q hmem t x ht ⟨hcut,hx⟩⟩
  change -m.reverse.level pos r (-q)-ε ≤ m.mean (projectedPotential pos q) t x z.2
  linarith only [hlo]

end
end FiniteRange.Games.TranslateModel
