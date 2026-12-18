import FiniteRange.Games.Assembly.RadialClosed
import FiniteRange.Games.Assembly.StrongFields
import FiniteRange.Games.Assembly.RadialSource

/-! H11. Translate both the affine potential and the height of a
radial contact. The additive constant cancels in the one-turn test. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem radial_shift (f : PayoffField X I J) (z y : X) (P : X →+ ℝ) (W : X → ℝ)
    {c R C e : ℝ}
    (h : RadialContact (latticeGame m.moves f) m.rule P W (y+z) c R C e) :
    RadialContact (latticeGame m.moves (fun x => f (x+z))) m.rule P (fun x => W (x+z))
      y c R C e := by
  refine ⟨h.zero,fun x => h.nonneg _,?_,?_⟩
  · intro x hx
    have hh := h.height (x+z) (by rwa [m.shift])
    rwa [m.shift] at hh
  intro x hx
  have hh := h.drift (x+z) (by rwa [m.shift])
  have hs := S_iterate_translate m.moves f m.rule z (fun x => P x+W x) 1 x
  rw [show (fun x => P (x+z)+W (x+z)) =
    (fun x => (P x+W (x+z))+P z) by funext x; rw [map_add]; ring] at hs
  rw [Game.S_iterate_add_const,Function.iterate_one,Function.iterate_one] at hs
  rw [map_add,← hs] at hh
  linarith only [hh]

def radialTest (P : X →+ ℝ) (n : ℕ) (a c A R C e : ℝ) (f : PayoffField X I J) :=
  a < ((latticeGame m.moves f).tilt P).average m.rule n 0 →
    ∃ y W, dist y 0 ≤ A ∧ RadialContact (latticeGame m.moves f) m.rule P W y c R C e

theorem radialTest_measurable (P : X →+ ℝ) (n : ℕ) (a c A R C e : ℝ) (hc : 0 ≤ C) :
    MeasurableSet {f | m.radialTest P n a c A R C e f} := by
  letI : Countable X := m.countable_sites
  let H := {f : PayoffField X I J | a < ((latticeGame m.moves f).tilt P).average m.rule n 0}
  let S := fun y => {f : PayoffField X I J |
    ∃ W, RadialContact (latticeGame m.moves f) m.rule P W y c R C e}
  have hh : MeasurableSet H :=
    measurableSet_lt measurable_const (m.mean_measurable id measurable_id P n 0)
  have hs (y : X) : MeasurableSet (S y) :=
    (radial_closed (fun x i j => x+m.moves i j) m.rule P y c R C e hc m.jump).measurableSet
  have he : {f | m.radialTest P n a c A R C e f} =
      Hᶜ ∪ ⋃ y ∈ {y | dist y 0 ≤ A}, S y := by
    ext f
    simp only [mem_setOf_eq,radialTest,mem_union,mem_compl_iff,H,mem_iUnion,S]
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun h' => by
      obtain ⟨y,W,hy,hw⟩ := h (not_not.mp h')
      exact ⟨y,hy,W,hw⟩),fun h ha => by
        obtain ⟨y,hy,W,hw⟩ := h.resolve_left (not_not.mpr ha)
        exact ⟨y,W,hy,hw⟩⟩
  rw [he]
  exact hh.compl.union ((m.finite 0 A).measurableSet_biUnion (fun y _ => hs y))

end
end FiniteRange.Games.TranslateModel
