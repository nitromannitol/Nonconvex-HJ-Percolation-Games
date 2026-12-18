import FiniteRange.Games.Assembly.ShortCommon
import FiniteRange.Games.FairPolicyValues

/-! L7 under both deviation alternatives of G1. On one field event
all starts and slopes admit a policy for each side. The probability-one
coin event may depend on the opposing policy. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def FairAverageValues {X : Type*} (G : Game X I J) (origin : X) (h : ℝ) : Prop :=
  (∃ max : MaxPolicy I J, ∃ min : MinPolicy I J,
    (∀ op : MinPolicy I J, ∀ᵐ c ∂fairCoinLaw, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
      h-δ≤G.playAverage max op origin n c) ∧
    (∀ op : MaxPolicy I J, ∀ᵐ c ∂fairCoinLaw, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
      G.playAverage op min origin n c≤h+δ)) ∧
  ((⨆ max, ⨅ min, ∫ c, liminf (fun n => G.playAverage max min origin n c) atTop ∂fairCoinLaw)=h ∧
    (⨅ min, ⨆ max, ∫ c, liminf (fun n => G.playAverage max min origin n c) atTop ∂fairCoinLaw)=h) ∧
  ((⨆ max, ⨅ min, ∫ c, limsup (fun n => G.playAverage max min origin n c) atTop ∂fairCoinLaw)=h ∧
    (⨅ min, ⨆ max, ∫ c, limsup (fun n => G.playAverage max min origin n c) atTop ∂fairCoinLaw)=h)

local instance (priority := 2000) policyMetric : MetricSpace (Site d) := euclideanMetric d
local instance (priority := 2000) policyPseudo : PseudoMetricSpace (Site d) :=
  (euclideanMetric d).toPseudoMetricSpace
local instance (priority := 2000) policyDist : Dist (Site d) :=
  (euclideanMetric d).toPseudoMetricSpace.toDist

theorem fair_average_values {q : I→J→Site d} {g : Ω→PayoffField (Site d) I J}
    {v : moveSpan q→ℝ} {M D : ℝ} (hg : StandingHypotheses μ g M) (hD : 1≤D)
    (hb : ∀ i j, ‖embed (q i j)‖≤D) (hc : GameConvergence μ q g .fair v D)
    (ht : StrongDeviations μ q g .fair v ∨ ExponentialDeviations q μ g .fair v) :
    ∀ᵐ ω ∂μ, ∀ (p : moveSpan q) (y : Site d),
      FairAverageValues (sampleGame q g ω p.val) y (v p) := by
  filter_upwards [common_short_totals hg hD hb hc ht,hg.bounded] with ω hw hp p y
  let G := sampleGame q g ω p.val
  let B := max (M+D*‖p.val‖) |v p|
  have hv : |v p|≤B := le_max_right _ _
  have hB := (abs_nonneg _).trans hv
  have hm : ∀ x i j, dist (G.next x i j) x≤D := by
    intro x i j
    change dist (embed (x+q i j)) (embed x)≤D
    rw [move_length]
    exact hb i j
  have hpay : ∀ x i j, |G.reward x i j|≤B :=
    fun x i j => (sampleGame_bound q g ω p.val hp hb x i j).trans (le_max_left _ _)
  exact ⟨G.fair_short_policies y hB hv hm hpay (hw p y),
    G.fair_expected_limit_values y hB hv hm hpay (hw p y)⟩

end
end FiniteRange.Games
