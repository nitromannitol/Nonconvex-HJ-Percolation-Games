import FiniteRange.Games.Assembly.BoundaryCap
import FiniteRange.Games.Assembly.BoundaryBarrier

/-! H9. The relative low-slope cap and terminal frontier exclude
both V=a and U<b. Connectedness and the second support comparison
select the strictly lower boundary sign. -/
open Set Metric FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundary_sign_of_low_cap (U V : E→ℝ) (p : E) {a b C : ℝ}
    (hab : a<b) (hV : Continuous V) (Low : Set E)
    (hLow : ∀ q, V q=a ∨ U q<b → q∈Low)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K) (hi : (0:E)∈interior K)
    (hrank : 1<Module.rank ℝ E)
    (hterminal : Disjoint {r : E | ‖r‖≤C ∧ p+r∈Low} (frontier K))
    (hcap : ∀ r∈K, p+r∈Low → ‖r‖≤C)
    (hbad : ∀ u k₁ k₂ : ℝ, a<u → u<k₁ → k₁<k₂ → k₂<b →
      (∀ r∈frontier K, k₂<V (p+r)) → False) :
    ∀ r∈frontier K, V (p+r)<a ∧ b≤U (p+r) := by
  have hfront (r : E) (hr : r∈frontier K) : V (p+r)≠a ∧ b≤U (p+r) := by
    have hmem := hK.isClosed.frontier_subset hr
    have hnot : p+r∉Low := fun h =>
      Set.disjoint_left.mp hterminal ⟨hcap r hmem h,h⟩ hr
    exact ⟨fun h => hnot (hLow _ (Or.inl h)),le_of_not_gt (fun h => hnot (hLow _ (Or.inr h)))⟩
  have hconn := frontier_connected hrank hK hconv hi
  have hv : Continuous (fun r : E => V (p+r)) := hV.comp (continuous_const.add continuous_id)
  rcases continuous_sign hv hconn.isPreconnected (fun r hr => (hfront r hr).1) with hlo | hhi
  · exact fun r hr => ⟨hlo r hr,(hfront r hr).2⟩
  have hf := hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  obtain ⟨r,hr,hm⟩ := hf.exists_isMinOn hconn.nonempty hv.continuousOn
  obtain ⟨k₂,hk₂,hk₂'⟩ := exists_between (lt_min hab (hhi r hr))
  obtain ⟨k₁,hk₁,hk₁'⟩ := exists_between hk₂
  obtain ⟨u,hu,hu'⟩ := exists_between hk₁
  exact (hbad u k₁ k₂ hu hu' hk₁' (lt_min_iff.mp hk₂').1
    (fun q hq => (lt_min_iff.mp hk₂').2.trans_le (hm hq))).elim

end
end FiniteRange.Games
