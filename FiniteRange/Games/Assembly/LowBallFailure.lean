import FiniteRange.Games.Assembly.SpatialLift
import Mathlib.MeasureTheory.Integral.Indicator

/-! The low-ball implication fails already at zero tilt. The two
probabilities have limits one and zero respectively. -/
open Set MeasureTheory Filter Topology
namespace FiniteRange.Games.Counterexample
variable {d : ℕ} {p : unitInterval} {w : ℕ → ℕ}
  {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def LowBallFailure (μ : Measure Ω) (G : Ω → Game (Site d) I J) :=
  ∀ rule : Rule,
    Tendsto (fun n : ℕ => μ {ω | ∃ x, ‖embed x‖ ≤ (n:ℝ) ∧
      (G ω).average rule n x < 2/3}) atTop (𝓝 1) ∧
    ∀ r > (0:ℝ), Tendsto (fun n : ℕ => μ {ω | ∀ x, ‖embed x‖ ≤ r*n →
      (G ω).average rule n x < 3/4}) atTop (𝓝 0)

theorem low_ball_failure {G : Ω → Game (Site d) I J}
    (hm : ∀ rule n x, Measurable (fun ω => (G ω).average rule n x))
    (hp : ∀ᵐ ω ∂μ, BallPairs (G ω)) : LowBallFailure μ G := by
  intro rule
  constructor
  · rw [← measure_univ (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.univ
    · intro n
      simp_rw [setOf_exists]
      apply MeasurableSet.iUnion
      intro x
      exact (MeasurableSet.const _).inter (measurableSet_lt (hm rule n x) measurable_const)
    filter_upwards [hp] with ω hω
    filter_upwards [hω 1 one_pos (1/10) (by norm_num)] with n hn
    obtain ⟨x,hx,he⟩ := hn.2
    have h := he rule false
    rw [evaluate] at h
    exact iff_of_true ⟨x,by simpa using hx,by linarith [(abs_le.mp h).2]⟩ (mem_univ _)
  intro r hr
  rw [← measure_empty (μ := μ)]
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
  · intro n
    simp_rw [setOf_forall]
    apply MeasurableSet.iInter
    intro x
    exact MeasurableSet.iInter fun _ => measurableSet_lt (hm rule n x) measurable_const
  filter_upwards [hp] with ω hω
  filter_upwards [hω r hr (1/10) (by norm_num)] with n hn
  obtain ⟨x,hx,he⟩ := hn.1
  have h := he rule false
  rw [evaluate] at h
  exact iff_of_false (fun ha => by linarith [ha x hx,(abs_le.mp h).1]) (notMem_empty _)

theorem plane_average_measurable (d : ℕ) (rule : Rule) (n : ℕ) (x : Site (d+2)) :
    Measurable (fun ω => (game (planeJump d) ω).average rule n x) := by
  have hm : Measurable (fun ω : BondField (Site (d+2)) => payment ω) := by
    apply measurable_pi_lambda
    intro z
    simp_rw [payment_local]
    exact sitePayment_measurable.comp (measurable_pi_apply z)
  exact (measurable_evaluation (fun y i j => y+displacement (planeJump d) i j) _ hm
    rule 1 1 n x).div_const _

theorem planar_low_ball_failure (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) : LowBallFailure (bondLaw (Site 2) p) planarGame :=
  low_ball_failure (plane_average_measurable 0) (planar_ball_pairs h₁₀ h₁₂ h₁₃)

theorem extended_low_ball_failure (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (d : ℕ) :
    LowBallFailure (bondLaw (Site (d+2)) p) (extendedGame d) := by
  apply low_ball_failure _ (extended_ball_pairs h₁₀ h₁₂ h₁₃ d)
  intro rule n x
  simp only [Game.average,Game.total,extendedGame_evaluation d _ rule zero_le_one]
  exact plane_average_measurable d rule n x

end FiniteRange.Games.Counterexample
