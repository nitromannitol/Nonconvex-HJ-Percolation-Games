import FiniteRange.Games.Assembly.LatticeSpatial
import FiniteRange.Games.SeparatedSpatial
import FiniteRange.Games.SymmetricGeneration
import FiniteRange.Games.VisitSpatial

/-! G1(i) and (ii). Obtain the ordered comparison on proportional boxes
from a single player's expected visits or from the separate signs. -/
open MeasureTheory Filter Real
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def LinearVisits (rule : Rule) (C : ℝ) :=
    (∀ x y : Site d, y-x∈moveGroup q →
      (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule x y (C*dist (embed x) (embed y))) ∨
    (∀ x y : Site d, y-x∈moveGroup q →
      (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule x y (C*dist (embed x) (embed y)))

omit [IsProbabilityMeasure μ] in
theorem visit_order {g : Ω → PayoffField (Site d) I J} {M D C : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
    (rule : Rule) (hC : 0 ≤ C) (hf : LinearVisits q rule C) : OrderedBoxes q μ g rule := by
  intro S hS _ _ _ ε he
  have hd := zero_le_one.trans hD
  have hm := hg.bound_nonneg
  refine ⟨2*(M+D*S)*C,1,1,by positivity,one_pos,one_pos,?_⟩
  intro N _
  refine ⟨{ω | ¬∀ x i j, |g ω x i j| ≤ M},?_,?_⟩
  · have hz : μ {ω | ¬∀ x i j, |g ω x i j| ≤ M} = 0 := hg.bounded
    rw [measureReal_def,hz,ENNReal.toReal_zero]
    positivity
  intro ω hw p hp n _ _ x y _ _ z hz _
  have hh := visit_spatial_comparison q rule hC hf (g ω) hm hd hS (not_not.mp hw)
    hb p hp n x y (hz ▸ z.property)
  rw [Game.average,Game.average,← sub_div]
  exact (div_le_div_of_nonneg_right (le_trans (le_abs_self _) hh) (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left he.le)

theorem separated_order (u v : Site d) (hne : ∀ i j, separatedMoves u v i j ≠ 0)
    {g : Ω → PayoffField (Site d) Bool Bool} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D)
    (hb : ∀ i j, ‖embed (separatedMoves u v i j)‖ ≤ D)
    (rule : Rule) : OrderedBoxes (separatedMoves u v) μ g rule := by
  let q := separatedMoves u v
  let e := fun a : Bool × Bool => q a.1 a.2
  obtain ⟨H,hH,hrep⟩ := move_group_signed_representation q (separated_basis_nonnegative u v)
  intro S hS R A hA ε he
  have hd := zero_le_one.trans hD
  obtain ⟨B,C,c,hB,hC,hc,ht⟩ := grouped_spatial_comparison (μ:=μ) q g rule e S R A hA
    hd hH (fun a => hb a.1 a.2) he (fun a η b hη hbp =>
      separated_directional_spatial u v hne g hg rule hS hd hb a.1 a.2 η b hη hbp)
  refine ⟨B,C,c,hB,hC,hc,?_⟩
  intro N hN
  obtain ⟨E,hE,hgood⟩ := ht N hN
  refine ⟨E,hE,?_⟩
  intro ω hw p hp n hn ht x y hx hy z hz ho
  obtain ⟨m,hm,hs⟩ := hrep z ho
  apply hgood ω hw p hp n hn ht x y hx hy
  refine ⟨m,?_,?_⟩
  · change y=x+directionSum (fun a : Bool×Bool => q a.1 a.2) m
    rw [← hm,hz,add_sub_cancel]
  rw [hz,embed_sub,← dist_eq_norm,dist_comm] at hs
  exact hs

end
end FiniteRange.Games
