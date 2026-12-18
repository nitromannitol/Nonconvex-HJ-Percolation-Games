import FiniteRange.Games.Assembly.LatticeOrders
import FiniteRange.Games.Assembly.LatticeGap

/-! G1(i) and (ii). Discharge the high-rank criterion through every
strong power on the actual generated subgroup. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
open scoped LatticeDistance

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule)

def AllEqual : Prop :=
  ∀ (origin : Site d) (i : ℕ),
    let m := onTranslate q hg hD hb rule origin
    m.level (moveGroupPosition q) (.strong i) = m.floorLevel (moveGroupPosition q) (.strong i)

theorem lattice_criterion (hr : 1 < Module.finrank ℝ (moveSpan q)) (ho : OrderedBoxes q μ g rule)
    (he : ∀ (origin : Site d) (i : ℕ),
      (onTranslate q hg hD hb rule origin).GapBound (moveGroupPosition q) (.strong i)) :
    AllEqual q hg hD hb rule := by
  intro origin i
  letI := Module.nontrivial_of_finrank_pos (Nat.zero_lt_of_lt hr)
  let m := onTranslate q hg hD hb rule origin
  have hs (j : ℕ) : m.HighRankCase (moveGroupPosition q) (realMoveBasis q) (.strong j) :=
    Or.inl ⟨he origin j,lattice_spatial q hg hD hb rule origin ho j⟩
  exact (m.high_rank_convergence (moveGroupPosition q) (realMoveBasis q)
    (moveGroupPosition_dist q) (moveGroup_coversSpace q) (moveGroup_separated q)
    (Module.one_lt_rank_of_one_lt_finrank hr) hg.bound_nonneg (onTranslate_pay q hg hD hb rule origin)
    (r:=.strong i) ⟨hs i,fun _ j _ _ => hs j⟩).1

theorem visit_levels_equal (hr : 1 < Module.finrank ℝ (moveSpan q))
    {C : ℝ} (hC : 0 ≤ C) (hf : LinearVisits q rule C) :
    AllEqual q hg hD hb rule := by
  apply lattice_criterion q hg hD hb rule hr (visit_order q hg hD hb rule hC hf)
  intro origin i
  apply visit_gap q hg hD hb rule origin
  rcases hf with h|h
  · exact Or.inl fun z hz => ⟨_,h 0 z (by rwa [sub_zero])⟩
  · exact Or.inr fun z hz => ⟨_,h 0 z (by rwa [sub_zero])⟩

theorem separated_levels_equal (u v : Site d) (hne : ∀ i j, separatedMoves u v i j ≠ 0)
    {g : Ω → PayoffField (Site d) Bool Bool} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D)
    (hb : ∀ i j, ‖embed (separatedMoves u v i j)‖ ≤ D)
    (rule : Rule) (hr : 1 < Module.finrank ℝ (moveSpan (separatedMoves u v))) :
    AllEqual (separatedMoves u v) hg hD hb rule :=
  lattice_criterion _ hg hD hb rule hr (separated_order u v hne hg hD hb rule)
    (separated_gap u v hne hg hD hb rule)

end
end FiniteRange.Games
