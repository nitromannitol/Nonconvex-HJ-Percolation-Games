import FiniteRange.Games.ContactShift
import FiniteRange.Games.RandomField

/-! A fixed translate, written with its chosen origin at zero. The embedding
controls net sizes. Stationarity and dependence concern entire site vectors. -/
open MeasureTheory ProbabilityTheory
namespace FiniteRange.Games
noncomputable section

structure TranslateModel (X I J : Type*) [AddCommGroup X] [MetricSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ) where
  moves : I → J → X
  rule : Rule
  D : ℝ
  one_le : 1 ≤ D
  jump : ∀ x i j, dist (x+moves i j) x ≤ D
  shift : ∀ x y z : X, dist (x+z) (y+z) = dist x y
  finite : ∀ x : X, ∀ r : ℝ, {y | dist y x ≤ r}.Finite
  embed : X → Space d
  iso : Isometry embed
  g : Ω → PayoffField X I J
  measurable : Measurable g
  stationary : Stationary μ g
  ρ : ℝ
  range_nonneg : 0 ≤ ρ
  indep : ∀ A B, SeparatedBy dist ρ A B → Indep (restrictionSigma g A) (restrictionSigma g B) μ

namespace TranslateModel
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)

theorem pos : 0 < m.D := zero_lt_one.trans_le m.one_le

theorem law (E : PayoffField X I J → X → Prop) (hE : MeasurableSet {f | E f 0})
    (he : ∀ f z, E (fun y => f (y+z)) 0 ↔ E f z) (z : X) :
    μ.real {ω | E (m.g ω) z} = μ.real {ω | E (m.g ω) 0} := by
  have htrans : (fun ω y => m.g ω (y+z)) ⁻¹' {f | E f 0} = {ω | E (m.g ω) z} :=
    Set.ext (fun ω => he _ _)
  have hg : Measurable (fun ω y => m.g ω (y+z)) :=
    measurable_pi_iff.mpr (fun y => (measurable_pi_apply (y+z)).comp m.measurable)
  rw [← htrans,measureReal_def,← Measure.map_apply hg hE,m.stationary z,
    Measure.map_apply m.measurable hE]
  rfl

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

abbrev game (ω : Ω) := latticeGame m.moves (m.g ω)

def mean (p : X →+ ℝ) (n : ℕ) (x : X) (ω : Ω) :=
  ((m.game ω).tilt p).average m.rule n x

theorem mean_measurable {A : Type*} [MeasurableSpace A] (g : A → PayoffField X I J)
    (hg : Measurable g) (p : X →+ ℝ) (n : ℕ) (x : X) :
    Measurable fun a => ((latticeGame m.moves (g a)).tilt p).average m.rule n x := by
  have hr : Measurable (fun a => ((latticeGame m.moves (g a)).tilt p).reward) := by
    refine measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun i =>
      measurable_pi_iff.mpr fun j => ?_
    simp only [latticeGame_tilt_reward]
    exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply y).comp hg))).sub_const _
  exact (measurable_evaluation (fun y i j => y+m.moves i j) _ hr m.rule 1 1 n x).div_const _

theorem mean_shift (f : PayoffField X I J) (p : X →+ ℝ) (n : ℕ) (x z : X) :
    ((latticeGame m.moves (fun y => f (y+z))).tilt p).average m.rule n x =
      ((latticeGame m.moves f).tilt p).average m.rule n (x+z) := by
  have h := S_iterate_translate m.moves f m.rule z p n x
  simp only [map_add] at h
  rw [Game.S_iterate_add_const,Game.dual_iterate_affine,Game.dual_iterate_affine,map_add] at h
  unfold Game.average
  congr 1
  linarith

theorem mean_local (f g : PayoffField X I J) (p : X →+ ℝ) (n : ℕ) (x : X)
    (hag : ∀ y, dist y x ≤ m.D*n → f y = g y) :
    ((latticeGame m.moves f).tilt p).average m.rule n x =
      ((latticeGame m.moves g).tilt p).average m.rule n x := by
  unfold Game.average Game.total
  rw [Game.evaluation_iterate,Game.evaluation_iterate]
  congr 1
  apply ((latticeGame m.moves f).tilt p).iterate_local_congr
    ((latticeGame m.moves g).tilt p) m.rule 1 1 m.pos.le m.jump (fun _ _ _ => rfl)
  · intro y hy i j
    rw [latticeGame_tilt_reward,latticeGame_tilt_reward,hag y hy]
  · intros
    rfl

end TranslateModel
end
end FiniteRange.Games
