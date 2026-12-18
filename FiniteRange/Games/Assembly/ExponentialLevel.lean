import FiniteRange.Games.Assembly.LatticeCriterion
import FiniteRange.Games.DiscountTail

/-! O3. The deterministic limit from pointwise concentration is
both strong thresholds on every translate, at every exponent. -/
open Filter Real MeasureTheory
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (q : I → J → Site d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule)

def Concentrates (μ : Measure Ω) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (v : moveSpan q → ℝ) :=
  ∀ p : moveSpan q, ∀ ε>0, ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
    μ.real {ω | ε < |(sampleGame q g ω p.val).average rule n x-v p|} ≤ C*exp (-c*n)

theorem exponential_levels {v : moveSpan q → ℝ} (ht : Concentrates q μ g rule v)
    (x : Site d) (i : ℕ) :
    let m := onTranslate q hg hD hb rule x
    m.level (moveGroupPosition q) (.strong i) = v ∧
      m.floorLevel (moveGroupPosition q) (.strong i) = v := by
  let m := onTranslate q hg hD hb rule x
  let pos := moveGroupPosition q
  let r := TailKind.strong i
  have hp := onTranslate_pay q hg hD hb rule x
  have hboth (p : moveSpan q) : m.level pos r p = v p ∧ m.floorLevel pos r p = v p := by
    have hh (ε : ℝ) (he : 0 < ε) : m.level pos r p ≤ v p + ε ∧ v p - ε ≤ m.floorLevel pos r p := by
      obtain ⟨c,C,hc,hC,hh⟩ := ht p ε he
      obtain ⟨K,hK,hall⟩ := eventual_fixed_tail_all_ages
        (fun n y => {ω | ε < |(sampleGame q g ω p.val).average rule n y-v p|}) hc hC hh
      apply m.strong_site_bounds pos (moveGroup_separated q) hp i p hK hc
      intro n _
      simp only [m,pos,onTranslate_mean,AddSubgroup.coe_zero,add_zero]
      exact hall n x
    obtain ⟨_,hl,hmid,hu,_⟩ := m.order pos r p hp
    have hu' : m.level pos r p ≤ v p := by
      by_contra! h
      linarith only [h,(hh _ (half_pos (sub_pos.mpr h))).1]
    have hl' : v p ≤ m.floorLevel pos r p := by
      by_contra! h
      linarith only [h,(hh _ (half_pos (sub_pos.mpr h))).2]
    exact ⟨le_antisymm hu' (hl'.trans (hl.trans (hmid.trans hu))),
      le_antisymm (hl.trans (hmid.trans (hu.trans hu'))) hl'⟩
  exact ⟨funext fun p => (hboth p).1,funext fun p => (hboth p).2⟩

end
end FiniteRange.Games
