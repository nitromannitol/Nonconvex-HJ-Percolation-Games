import FiniteRange.Games.MoveGroupBridge
import FiniteRange.Games.Assembly.LevelCompactTail

/-! G1. Interpret the general estimates on a genuine move-lattice
translate with the Euclidean distance and the real move span. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (q : I → J → Site d)

namespace LatticeDistance
scoped instance (priority := 2000) : MetricSpace ↥(moveGroup q) := moveGroupMetric q
scoped instance (priority := 2000) : PseudoMetricSpace ↥(moveGroup q) :=
  (moveGroupMetric q).toPseudoMetricSpace
scoped instance (priority := 2000) : Dist ↥(moveGroup q) := moveGroupDist q
end LatticeDistance
open scoped LatticeDistance

theorem moveGroup_separated (x y : moveGroup q) (h : dist x y < 1) : x = y := by
  apply Subtype.ext
  funext i
  rw [moveGroup_ambient_dist,dist_eq_norm] at h
  have hi := (PiLp.norm_apply_le (embed x.val-embed y.val) i).trans_lt h
  change |(x.val i:ℝ)-(y.val i:ℝ)| < 1 at hi
  have hz : |x.val i-y.val i| < (1:ℤ) := by exact_mod_cast hi
  rw [abs_lt] at hz
  omega

variable {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule) (origin : Site d)

def onTranslate : TranslateModel ↥(moveGroup q) I J μ d where
  moves := liftMove q
  rule := rule
  D := D
  one_le := hD
  jump x i j := by
    rw [moveGroup_ambient_dist]
    change dist (embed (x.val+q i j)) (embed x.val) ≤ D
    rw [move_length]
    exact hb i j
  shift x y z := by
    rw [moveGroup_ambient_dist,moveGroup_ambient_dist]
    change dist (embed (x.val+z.val)) (embed (y.val+z.val)) = _
    rw [embed_add,embed_add,dist_add_right]
  finite := moveGroup_finite_ball q
  embed := fun x => embed x.val
  iso := Isometry.of_dist_eq fun x y => (moveGroup_ambient_dist q x y).symm
  g := translateField q origin g
  measurable := translateField_measurable q origin g hg.measurable
  stationary := translateField_stationary q origin μ g hg.measurable hg.stationary
  ρ := (translateField_finiteRange q origin μ g hg.finiteRange).choose
  range_nonneg := (translateField_finiteRange q origin μ g hg.finiteRange).choose_spec.1
  indep := (translateField_finiteRange q origin μ g hg.finiteRange).choose_spec.2

theorem onTranslate_pay :
    ∀ᵐ ω ∂μ, ∀ x i j, |(onTranslate q hg hD hb rule origin).g ω x i j| ≤ M :=
  translateField_bounded q origin μ g hg.bounded

theorem onTranslate_game (ω : Ω) (p : moveSpan q) :
    (onTranslate q hg hD hb rule origin).tiltedGame (moveGroupPosition q) ω p =
      translateGame q origin g ω p := by
  have hh : ((latticeGame (liftMove q) (translateField q origin g ω)).tilt
      (projectedPotential (moveGroupPosition q) p)).reward =
      (translateGame q origin g ω p).reward := by
    funext x i j
    rw [latticeGame_tilt_reward]
    rfl
  exact congrArg (fun f => Game.mk f (fun x i j => x+liftMove q i j)) hh

theorem onTranslate_mean [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (ω : Ω) (p : moveSpan q) (n : ℕ) (x : moveGroup q) :
    (onTranslate q hg hD hb rule origin).mean (projectedPotential (moveGroupPosition q) p)
      n x ω = (sampleGame q g ω p.val).average rule n (origin+x.val) := by
  change ((onTranslate q hg hD hb rule origin).tiltedGame (moveGroupPosition q) ω p).average
    rule n x = _
  rw [onTranslate_game,translateGame_average]

end
end FiniteRange.Games
