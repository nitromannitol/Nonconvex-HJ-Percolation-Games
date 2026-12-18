import FiniteRange.Games.Assembly.ExponentialBoxes
import FiniteRange.Games.Assembly.ExponentialLevel

/-! O3. A single-site bound uniform in the starting point extends
to any compact set of slopes on any proportional ball. -/
open Filter MeasureTheory Real Set
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule) (origin : Site d)

theorem exponential_ball {v : moveSpan q → ℝ} (ht : Concentrates q μ g rule v)
    (p : moveSpan q) (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    let m := onTranslate q hg hD hb rule origin
    ∀ᶠ z in expHorizons.good μ, ∀ x, dist x 0≤A*z.1 →
      |m.mean (projectedPotential (moveGroupPosition q) p) z.1 x z.2-v p|≤ε := by
  obtain ⟨R,hR⟩ := exists_nat_gt (‖embed origin‖+A)
  obtain ⟨c,C,hc,hC,hh⟩ := ht p ε he
  obtain ⟨K,hK,hall⟩ := eventual_fixed_tail_all_ages
    (fun n y => {ω | ε < |(sampleGame q g ω p.val).average rule n y-v p|}) hc hC hh
  obtain ⟨B,hB,hbox⟩ := proportional_horizon_tail q g p.val rule (v p) R (ε:=ε) hc hK
    (μ:=μ) (fun n _ => hall n)
  dsimp only
  rw [expHorizons.eventually_pair μ]
  refine ⟨c/2,B,half_pos hc,hB,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show -(c/2)*(n:ℝ) = -c*n/2 by ring]
  refine le_trans (measureReal_mono ?_) (hbox n hn)
  intro ω hw
  change ¬∀ x : moveGroup q, dist x 0 ≤ A*(n:ℝ) → _ at hw
  push Not at hw
  obtain ⟨x,hx,hbad⟩ := hw
  refine ⟨origin+x.val,?_,?_⟩
  · rw [moveGroup_ambient_dist,AddSubgroup.coe_zero,embed_zero,dist_zero_right] at hx
    rw [embed_add,dist_zero_right]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh := mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α:=ℝ) n)
    exact (norm_add_le _ _).trans (by
      linarith only [hx,hh,le_mul_of_one_le_right (norm_nonneg (embed origin)) hn'])
  · simpa only [onTranslate_mean] using hbad

theorem exponential_compact {v : moveSpan q → ℝ} (ht : Concentrates q μ g rule v)
    {Q : Set (moveSpan q)} (hQ : IsCompact Q) :
    let m := onTranslate q hg hD hb rule origin
    ExponentialHorizon (fun ω (p : Q) => m.tiltedGame (moveGroupPosition q) ω p.val)
      m.rule 0 (fun p : Q => v p.val) μ := by
  let m := onTranslate q hg hD hb rule origin
  let pos := moveGroupPosition q
  have hv : m.level pos (.strong 0) = v := (exponential_levels q hg hD hb rule ht origin 0).1
  dsimp only
  intro A _ ε he
  have hh := m.compact_good_of_points pos (moveGroupPosition_dist q)
    (onTranslate_pay q hg hD hb rule origin) hQ he expHorizons (A:=A) (r:=.strong 0) (by
      rw [hv]
      exact fun p _ => exponential_ball q hg hD hb rule origin ht p A (half_pos he))
  rw [hv,expHorizons.eventually_pair μ] at hh
  apply expHorizons.mono _ hh
  exact Eventually.of_forall fun n => measureReal_mono
    (fun ω ⟨p,x,hx,hbad⟩ hgood => (not_le.mpr hbad) (hgood p x hx))
    (measure_ne_top μ _)

end
end FiniteRange.Games
