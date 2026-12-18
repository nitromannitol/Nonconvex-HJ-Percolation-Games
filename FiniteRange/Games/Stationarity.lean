import FiniteRange.Games.RandomField
import FiniteRange.Games.Affine

/-! S1 and H2: translating the field and starting point commutes with
finite evaluation and therefore preserves the distribution of values. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
/-- The payoff array at a fixed tilt is a measurable function of the entire
given field. -/
theorem tiltedPayoff_measurable (q : I → J → Site d) (p : Space d)
    (g : Ω → PayoffField (Site d) I J) (hg : Measurable g) :
    Measurable (fun ω x i j => g ω x i j-linearPotential p (q i j)) := by
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
    ((measurable_pi_apply x).comp hg)))).sub_const _

omit [MeasurableSpace Ω] in
theorem evaluation_translate (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p : Space d) (rule : Rule) (a b : ℝ) (n : ℕ) (x z : Site d) :
    (sampleGame q (fun ω x => g ω (x+z)) ω p).evaluation rule a b n x =
      (sampleGame q g ω p).evaluation rule a b n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    change a*(g ω (x+z) i j-linearPotential p (q i j)) +
        b*(sampleGame q (fun ω x => g ω (x+z)) ω p).evaluation rule a b n (x+q i j) =
      a*(g ω (x+z) i j-linearPotential p (q i j)) +
        b*(sampleGame q g ω p).evaluation rule a b n (x+z+q i j)
    rw [ih]
    rw [show x+q i j+z = x+z+q i j by abel]

theorem sample_evaluation_measurable (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (p : Space d) (rule : Rule) (a b : ℝ) (n : ℕ) (x : Site d) :
    Measurable (fun ω => (sampleGame q g ω p).evaluation rule a b n x) :=
  measurable_evaluation (fun x i j => x+q i j) _ (tiltedPayoff_measurable q p g hg) rule a b n x

theorem evaluation_stationary (μ : Measure Ω) (q : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (hg : Measurable g) (hstat : Stationary μ g)
    (p : Space d) (rule : Rule) (a b : ℝ) (n : ℕ) (x z : Site d) :
    IdentDistrib (fun ω => (sampleGame q g ω p).evaluation rule a b n x)
      (fun ω => (sampleGame q g ω p).evaluation rule a b n (x+z)) μ μ := by
  have hshift : Measurable (fun ω x => g ω (x+z)) :=
    measurable_pi_iff.mpr (fun x => (measurable_pi_apply (x+z)).comp hg)
  let F : PayoffField (Site d) I J → ℝ := fun f =>
    (sampleGame q id f p).evaluation rule a b n x
  have hF : Measurable F := sample_evaluation_measurable q id measurable_id p rule a b n x
  refine ⟨(sample_evaluation_measurable q g hg p rule a b n x).aemeasurable,
    (sample_evaluation_measurable q g hg p rule a b n (x+z)).aemeasurable,?_⟩
  simp_rw [← evaluation_translate q g _ p rule a b n x z]
  change μ.map (F ∘ g) = μ.map (F ∘ fun ω x => g ω (x+z))
  rw [← Measure.map_map hF hg,← Measure.map_map hF hshift,hstat z]

/-- The same stationarity statement holds for the normalized finite horizon. -/
theorem average_stationary (μ : Measure Ω) (q : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (hg : Measurable g) (hstat : Stationary μ g)
    (p : Space d) (rule : Rule) (n : ℕ) (x z : Site d) :
    IdentDistrib (fun ω => (sampleGame q g ω p).average rule n x)
      (fun ω => (sampleGame q g ω p).average rule n (x+z)) μ μ := by
  exact (evaluation_stationary μ q g hg hstat p rule 1 1 n x z).comp
    (measurable_id.div_const (n:ℝ))

end
end FiniteRange.Games
