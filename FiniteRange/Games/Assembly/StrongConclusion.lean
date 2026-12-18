import FiniteRange.Games.Assembly.CommonLevel
import FiniteRange.Games.Assembly.GameConclusion

/-! G1. Read all evaluations in the original field, take a countable
intersection over starting sites, and return to the discount parameter. -/
open MeasureTheory Filter Topology
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  {hg : StandingHypotheses μ g M} {hD : 1 ≤ D} {hb : ∀ i j, ‖embed (q i j)‖ ≤ D}
  {rule : Rule}

theorem canonical_convergence (he : AllEqual q hg hD hb rule) :
    let h := (onTranslate q hg hD hb rule 0).level (moveGroupPosition q) (.strong 0)
    GameConvergence μ q g rule h D ∧ StrongDeviations μ q g rule h := by
  let pos := moveGroupPosition q
  let m := onTranslate q hg hD hb rule
  let h := (m 0).level pos (.strong 0)
  have hrule (x : Site d) : (onTranslate q hg hD hb rule x).rule = rule := rfl
  have hp := onTranslate_pay q hg hD hb rule
  have hv (x : Site d) (i : ℕ) : (m x).CompactLimits pos (.strong i) h := by
    rw [show h = (m x).level pos (.strong i) from (level_independent q he x i).symm]
    exact (m x).limits_of_equal pos (moveGroupPosition_dist q) hg.bound_nonneg
      (hp x) (he x i)
  have hev : ∀ᵐ ω ∂μ, CompactEvent q g rule h ω := by
    filter_upwards [ae_all_iff.mpr (fun x => (hv x 0).2.2)] with ω hw x Q hQ
    simpa only [m,pos,hrule,onTranslate_game] using hw x Q hQ
  refine ⟨⟨(hv 0 0).1,hev.mono (fun _ hw => ⟨hw,CompactEvent.starts q g rule h hw⟩),?_⟩,?_⟩
  · intro x p a ha
    have hm := (m x).coincident_moments pos (moveGroupPosition_dist q) hg.bound_nonneg
      (hp x) p (r:=.strong 0) (congrFun (he x 0).symm p) 0 (zero_lt_one.trans_le ha)
    have hlevel : (m x).level pos (.strong 0) = h := level_independent q he x 0
    rw [hlevel] at hm
    constructor
    · simpa only [m,pos,onTranslate_mean,AddSubgroup.coe_zero,add_zero] using hm.1
    · simpa only [Function.comp_def,m,pos,hrule,onTranslate_game,translateGame_discountValue,
        AddSubgroup.coe_zero,add_zero,one_div,inv_inv] using hm.2.comp tendsto_inv_nhdsGT_zero
  · intro x Q hQ i
    simpa only [m,pos,hrule,onTranslate_game] using (hv x i).2.1 Q hQ

theorem all_equal_convergence (he : AllEqual q hg hD hb rule) :
    ∃ h, GameConvergence μ q g rule h D ∧ StrongDeviations μ q g rule h := by
  exact ⟨_,canonical_convergence q he⟩

end
end FiniteRange.Games
