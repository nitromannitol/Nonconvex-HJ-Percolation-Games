import FiniteRange.Games.Assembly.StrongConclusion
import FiniteRange.Games.Assembly.ExponentialCompact

/-! O3. Pass from fixed-tilt concentration to the simultaneous
horizon and discount statements with compact exponential tails. -/
open MeasureTheory
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule)

def ExponentialDeviations (μ : Measure Ω) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (v : moveSpan q → ℝ) :=
  ∀ (x : Site d) (Q : Set (moveSpan q)), IsCompact Q →
    let G := fun ω (p : Q) => translateGame q x g ω p.val
    let h := fun p : Q => v p.val
    ExponentialHorizon G rule 0 h μ ∧ ExponentialDiscount G rule 0 h μ

include hg hD hb in
theorem exponential_convergence {v : moveSpan q → ℝ} (ht : Concentrates q μ g rule v) :
    GameConvergence μ q g rule v D ∧ ExponentialDeviations q μ g rule v := by
  have hv := exponential_levels q hg hD hb rule ht
  have he : AllEqual q hg hD hb rule :=
    fun x i => (hv x i).1.trans (hv x i).2.symm
  constructor
  · have h := (canonical_convergence q he).1
    rwa [(hv 0 0).1] at h
  intro x Q hQ
  let m := onTranslate q hg hD hb rule x
  let pos := moveGroupPosition q
  let G := fun ω (p : Q) => m.tiltedGame pos ω p.val
  let h := fun p : Q => v p.val
  have hlev : m.level pos (.strong 0) = v := (hv x 0).1
  obtain ⟨B,hB,hval,hpay⟩ := m.compact_game_bounds pos (moveGroupPosition_dist q)
    hg.bound_nonneg (onTranslate_pay q hg hD hb rule x) hQ (r:=.strong 0)
  rw [hlev] at hval
  have hh : ExponentialHorizon G m.rule 0 h μ :=
    exponential_compact q hg hD hb rule x ht hQ
  have hd := exp_discount G m.rule 0 h hB m.pos.le hval hpay
    (Filter.Eventually.of_forall fun ω p y i j => m.jump y i j) hh
  have hG : G = (fun ω (p : Q) => translateGame q x g ω p.val) :=
    funext fun ω => funext fun p => onTranslate_game q hg hD hb rule x ω p.val
  rw [hG] at hh hd
  exact ⟨hh,hd⟩

end
end FiniteRange.Games
