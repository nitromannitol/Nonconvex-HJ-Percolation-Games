import FiniteRange.Games.Assembly.BoxThresholdGap
import FiniteRange.Games.EscapingTiedTrees

/-! O4. The retained-tree progress test forces the boundedness
alternative on the move span. The region may be a singleton, a ball
on a move translate, or any nonempty subregion of the same size. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype A] [Nonempty A] {d : ℕ}

theorem tied_tree_gap (tree : TurnTree A) (q : A→Site d)
    (g : Ω→PayoffField (Site d) A Unit) {M : ℝ} (hs : StandingHypotheses μ g M)
    (E : Submodule ℝ (Space d)) (hq : ∀ a, embed (q a)∈E)
    (hprogress : ∀ e : Space d, e∈E → ‖e‖=1 → tree.value (fun l=> -linearPotential e (q l))=0 →
      ∃ u : Space d, ∃ a>0, ∀ p : TurnTree.MaxTurnPlan (tree.orderedRetained (fun l=> -linearPotential e (q l))),
        ∀ r : TurnTree.MinTurnPlan (tree.orderedRetained (fun l=> -linearPotential e (q l))),
        a≤(tree.orderedRetained (fun l=> -linearPotential e (q l))).planValue (fun l=>linearPotential u (q l)) p r)
    (r : TailKind) (C ε : ℝ) (hε : 0<ε) :
    ∃ R : ℝ, ∀ p ∈ E, |tree.value (fun l => -linearPotential p (q l))| ≤ C →
      ∀ (x : Site d) (D : ℕ) (B : ℕ → Set (Site d)), (∀ n, (B n).Nonempty) →
      (∀ n, ∀ y ∈ B n, dist (embed y) (embed x) ≤ D*n) →
      ε ≤ regionGap μ r B (fun n ω y => tree.tiltedTotal q p (g ω) n y/n) → ‖p‖ ≤ R := by
  by_contra! h
  choose p hp hσ x D B hb hx hgap hnorm using fun n : ℕ => h n
  have ht : Tendsto (fun n => ‖p n‖) atTop atTop :=
    tendsto_atTop_mono (fun n => (hnorm n).le) tendsto_natCast_atTop_atTop
  obtain ⟨φ,_,a,ha⟩ := escaping_tied_tree_tail tree q g hs E hq hprogress p hp ht
    (Eventually.of_forall hσ)
  obtain ⟨j,c,hc,hj⟩ := (ha (ε/3) (by positivity)).exists
  have he := exponential_region_gap r (B (φ j)) (x (φ j)) (D (φ j))
    (hb (φ j)) (hx (φ j)) (fun n ω y => tree.tiltedTotal q (p (φ j)) (g ω) n y/n)
    (μ:=μ) (ε:=ε/3) (a:=a j) hc (by norm_num : (0:ℝ)<4) hj
  linarith only [hε,(hgap (φ j)).trans he]

end
end FiniteRange.Games
