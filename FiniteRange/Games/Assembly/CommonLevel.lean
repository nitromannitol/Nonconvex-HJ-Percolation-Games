import FiniteRange.Games.Assembly.LatticeCriterion
import FiniteRange.Games.Assembly.MomentTransfer
import FiniteRange.Games.Stationarity

/-! Once the levels agree, bounded convergence identifies their common
value with a limit of expectations. Stationarity removes both the
choice of lattice translate and the tail exponent from that value. -/
open MeasureTheory Filter Topology
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
open scoped LatticeDistance

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  {hg : StandingHypotheses μ g M} {hD : 1 ≤ D} {hb : ∀ i j, ‖embed (q i j)‖ ≤ D}
  {rule : Rule}

theorem level_expectation (he : AllEqual q hg hD hb rule)
    (origin : Site d) (i : ℕ) (p : moveSpan q) :
    Tendsto (fun n : ℕ => ∫ ω, (sampleGame q g ω p.val).average rule n 0 ∂μ) atTop
      (𝓝 ((onTranslate q hg hD hb rule origin).level (moveGroupPosition q) (.strong i) p)) := by
  let m := onTranslate q hg hD hb rule origin
  let pos := moveGroupPosition q
  let v := m.level pos (.strong i) p
  let f := fun n ω => m.mean (projectedPotential pos p) n 0 ω
  have hp := onTranslate_pay q hg hD hb rule origin
  have hlim := (m.limits_of_equal pos (moveGroupPosition_dist q)
    hg.bound_nonneg hp (r:=.strong i) (he origin i)).2.2
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 v) := by
    filter_upwards [hlim] with ω hω
    have hv := (hω {p} isCompact_singleton).1
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hv 0 le_rfl (ε/2) (half_pos hε)] with n hn
    rw [Real.dist_eq]
    exact (hn ⟨p,rfl⟩ 0 (by simp)).trans_lt (half_lt_self hε)
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) μ :=
    Eventually.of_forall fun n => (m.mean_measurable m.g m.measurable
      (projectedPotential pos p) n 0).aestronglyMeasurable
  have hbd : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ M+m.D*‖p‖ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards [hp] with ω hω
    rw [Real.norm_eq_abs]
    exact (m.tiltedGame pos ω p).average_bound rule
      (m.projected_payoff pos (moveGroupPosition_dist q) p hω) hn 0
  have ht := tendsto_integral_filter_of_dominated_convergence
    (f:=fun _ : Ω => v) (fun _ => M+m.D*‖p‖) hm hbd (integrable_const _) hl
  have heq (n : ℕ) : (∫ ω, f n ω ∂μ) =
      ∫ ω, (sampleGame q g ω p.val).average rule n 0 ∂μ := by
    simpa only [f,m,pos,onTranslate_mean,AddSubgroup.coe_zero,add_zero,zero_add] using
      (average_stationary μ q g hg.measurable hg.stationary p.val rule n 0 origin).integral_eq.symm
  simpa only [heq,integral_const,probReal_univ,one_smul] using ht

theorem level_independent (he : AllEqual q hg hD hb rule)
    (origin : Site d) (i : ℕ) :
    (onTranslate q hg hD hb rule origin).level (moveGroupPosition q) (.strong i) =
    (onTranslate q hg hD hb rule 0).level (moveGroupPosition q) (.strong 0) :=
  funext fun p => tendsto_nhds_unique
    (level_expectation q he origin i p) (level_expectation q he 0 0 p)

end
end FiniteRange.Games
