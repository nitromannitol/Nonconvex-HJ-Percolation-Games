import FiniteRange.Games.Assembly.Benchmarks
import FiniteRange.Games.AverageValue

/-! G4. The announced vertical sign is observed before the
horizontal response. At zero tilt the prefix guarantees hold for
each start on the same event as the coupled density limits. -/
open Filter MeasureTheory Set Topology
namespace FiniteRange.Games
noncomputable section

local instance (priority := 2000) edgeMetric : MetricSpace (Site 2) := euclideanMetric 2
local instance (priority := 2000) edgePseudoMetric : PseudoMetricSpace (Site 2) :=
  (euclideanMetric 2).toPseudoMetricSpace
local instance (priority := 2000) edgeDist : Dist (Site 2) :=
  (euclideanMetric 2).toPseudoMetricSpace.toDist

def EdgeAverageValues (G : Game (Site 2) Bool Bool) (x : Site 2) (h : ℝ) : Prop :=
  (∃ max : MaxPolicy Bool Bool, ∃ min : MinPolicy Bool Bool, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
      (∀ op : MinPolicy Bool Bool, h-δ≤G.policyAverage .minFirst max op x n) ∧
      (∀ op : MaxPolicy Bool Bool, G.policyAverage .minFirst op min x n≤h+δ)) ∧
  ((⨆ max, ⨅ min, liminf (G.policyAverage .minFirst max min x) atTop)=h ∧
    (⨅ min, ⨆ max, liminf (G.policyAverage .minFirst max min x) atTop)=h) ∧
  ((⨆ max, ⨅ min, limsup (G.policyAverage .minFirst max min x) atTop)=h ∧
    (⨅ min, ⨆ max, limsup (G.policyAverage .minFirst max min x) atTop)=h)

theorem edge_average_values :
    ∃ v, DensityConclusion edgeLabelLaw edgeMoves edgeDensityField v ∧
      ∀ᵐ ω ∂edgeLabelLaw, ∀ θ x,
        let G := sampleGame edgeMoves (edgeDensityField θ) ω 0
        let h := v .minFirst θ 0
        Tendsto (fun n => G.average .minFirst n x) atTop (𝓝 h) ∧
        Tendsto (fun l => G.discountValue .minFirst l x) (𝓝[>] 0) (𝓝 h) ∧
        EdgeAverageValues G x h := by
  obtain ⟨v,hv⟩ := diagonal_edge_benchmark
  refine ⟨v,hv,?_⟩
  filter_upwards [hv.2.2.2.2] with ω hw θ x
  let G := sampleGame edgeMoves (edgeDensityField θ) ω 0
  let h := v .minFirst θ 0
  have hpay (y : Site 2) (i j : Bool) : |G.reward y i j| ≤ 1 := by
    change |edgeDensityField θ ω y i j - linearPotential 0 (edgeMoves i j)| ≤ 1
    simpa [linearPotential] using edgeDensityField_bounded θ ω y i j
  have hd (y : Site 2) (i j : Bool) : dist (G.next y i j) y ≤ Real.sqrt 2 :=
    (move_length edgeMoves y i j).trans_le (edgeMove_length i j).le
  have hh : |h| ≤ 1 := by
    obtain ⟨hl,hu⟩ := hv.2.1 .minFirst θ
    exact (abs_of_nonneg hl).trans_le hu
  have hlim : ∀ A≥0, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ y : Site 2, dist y x≤A*n →
      |G.average .minFirst n y-h|≤ε := by
    intro A _ ε he
    obtain ⟨K,hK⟩ := exists_nat_gt (A+‖embed x‖)
    apply eventually_atTop.mp
    filter_upwards [(hw .minFirst θ K {0} isCompact_singleton ε he).1,eventually_ge_atTop 1]
      with n hn hn' y hy
    apply (hn y _ 0 rfl).le
    change dist (embed y) (embed x) ≤ _ at hy
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have hk := mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg (α:=ℝ) n)
    refine (dist_triangle _ (embed x) _).trans ?_
    rw [dist_zero_right]
    linarith only [hy,hk,le_mul_of_one_le_right (norm_nonneg (embed x)) hn1]
  refine ⟨?_,?_,G.average_policy_guarantees .minFirst zero_le_one hh hd hpay x hlim,
    G.average_prefix_limit_values .minFirst zero_le_one hh hd hpay x hlim⟩
  · rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [(hw .minFirst θ 1 {0} isCompact_singleton ε he).1,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist (embed x) 0))]
      with n hn hx
    rw [Real.dist_eq]
    exact hn x (by simpa using hx) 0 rfl
  · rw [Metric.tendsto_nhds]
    intro ε he
    have ht := tendsto_inv_nhdsGT_zero (𝕜:=ℝ)
    filter_upwards [ht.eventually (hw .minFirst θ 1 {0} isCompact_singleton ε he).2,
      ht.eventually (eventually_ge_atTop (dist (embed x) 0))] with l hl hx
    have h₁ := hl x (by simpa using hx) 0 rfl
    rw [one_div,inv_inv] at h₁
    rw [Real.dist_eq]
    exact h₁

end
end FiniteRange.Games
