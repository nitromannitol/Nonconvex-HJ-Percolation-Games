import FiniteRange.Games.IntermediateLimits
import FiniteRange.Shared.GameNonconvergence

/-! C5. On one event, each evaluation separately has every intermediate
cluster value, simultaneously at all starts under every rule. -/
open MeasureTheory Filter Topology
namespace FiniteRange.Games.Counterexample
variable {d : ℕ} {p : unitInterval} {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {G : BondField (Site d) → Game (Site d) I J}

theorem CounterexampleAt.intermediate (h : CounterexampleAt p G) :
    ∀ᵐ ω ∂bondLaw (Site d) p, ∀ x rule, ∀ c : ℝ, 1/2 ≤ c → c ≤ 1 →
      MapClusterPt c atTop (fun n => (G ω).average rule n x) ∧
      MapClusterPt c (𝓝[>] (0:ℝ)) (fun r => (G ω).discountValue rule r x) := by
  filter_upwards [h.subsequences id tendsto_id] with ω hw x rule
  obtain ⟨⟨t,ht,hh⟩,s,hs,hl⟩ := hw
  have hb (y : Site d) (i : I) (j : J) : |(G ω).reward y i j| ≤ 1 := by
    obtain ⟨ha,hb⟩ := h.bounded ω y i j
    rwa [abs_of_nonneg ha]
  exact (G ω).intermediate_evaluation_clusters rule zero_le_one hb x s t hs ht
    (hl x rule).1 (hh x rule).1 (hl x rule).2 (hh x rule).2

end FiniteRange.Games.Counterexample
