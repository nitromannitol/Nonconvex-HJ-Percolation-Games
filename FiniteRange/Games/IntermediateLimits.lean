import FiniteRange.Games.Continuity
import FiniteRange.Games.Comparison
import Mathlib.Topology.Order.IntermediateValue

/-! C5: the intermediate accumulation values of each evaluation separately,
from vanishing horizon increments and discount continuity. -/

open Filter Topology Metric

namespace FiniteRange.Games

noncomputable section

theorem sequence_intermediate_cluster {f : ℕ → ℝ} {a b c : ℝ}
    (ha : MapClusterPt a atTop f) (hb : MapClusterPt b atTop f)
    (hac : a<c) (hcb : c<b)
    (hstep : Tendsto (fun n => |f (n+1)-f n|) atTop (𝓝 0)) :
    MapClusterPt c atTop f := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hs
  rw [frequently_atTop]
  intro N
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((tendsto_order.mp hstep).2 ε hε)
  have hlo := ha.frequently (eventually_lt_nhds hac)
  have hhi := hb.frequently (eventually_gt_nhds hcb)
  obtain ⟨n,hn,hlo'⟩ := frequently_atTop.mp hlo (max N M+1)
  obtain ⟨m,hm,hhi'⟩ := frequently_atTop.mp hhi n
  have hex : ∃ k : ℕ, n≤k ∧ c≤f k := ⟨m,hm,hhi'.le⟩
  let k := Nat.find hex
  have hk : n≤k ∧ c≤f k := Nat.find_spec hex
  have hkn : n<k := by
    by_contra! h
    have he : k=n := le_antisymm h hk.1
    rw [he] at hk
    exact (not_le_of_gt hlo') hk.2
  have hk0 : 0<k := by omega
  have hpre : f (k-1)<c := by
    by_contra! h
    exact (Nat.find_min' hex ⟨by omega,h⟩).not_gt (by omega)
  have hinc := hM (k-1) (by omega)
  rw [Nat.sub_add_cancel hk0] at hinc
  refine ⟨k,by omega,hball ?_⟩
  rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hk.2)]
  have h := (abs_le.mp hinc.le).2
  linarith

theorem discount_intermediate_cluster {f : ℝ → ℝ} {a b c : ℝ}
    (hc : ContinuousOn f (Set.Ioc 0 1))
    (ha : MapClusterPt a (𝓝[>] 0) f) (hb : MapClusterPt b (𝓝[>] 0) f)
    (hac : a<c) (hcb : c<b) : MapClusterPt c (𝓝[>] 0) f := by
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  have hcs : c ∈ s := mem_of_mem_nhds hs
  have hlo := ha.frequently (eventually_lt_nhds hac)
  have hhi := hb.frequently (eventually_gt_nhds hcb)
  -- Test the desired frequency against an arbitrary right neighborhood.
  rw [frequently_iff]
  intro t ht
  obtain ⟨ε,hε,hεt⟩ := Metric.mem_nhdsWithin_iff.mp ht
  have hε₁ : 0 < min ε 1 := lt_min hε zero_lt_one
  have hnear : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0<r ∧ r<min ε 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε₁)] with r hr hr'
    exact ⟨hr,hr'⟩
  obtain ⟨r,hlo',hr⟩ := (hlo.and_eventually hnear).exists
  obtain ⟨q,hhi',hq⟩ := (hhi.and_eventually hnear).exists
  have hI : Set.Icc (min r q) (max r q) ⊆ Set.Ioc (0:ℝ) 1 := by
    intro x hx
    exact ⟨(lt_min hr.1 hq.1).trans_le hx.1,
      hx.2.trans (max_le (hr.2.le.trans (min_le_right _ _)) (hq.2.le.trans (min_le_right _ _)))⟩
  have hcv := hc.mono hI
  have hmem : c ∈ f '' Set.Icc (min r q) (max r q) := by
    rcases le_total r q with h|h
    · rw [min_eq_left h,max_eq_right h] at hcv ⊢
      exact intermediate_value_Icc h hcv ⟨hlo'.le,hhi'.le⟩
    · rw [min_eq_right h,max_eq_left h] at hcv ⊢
      exact intermediate_value_Icc' h hcv ⟨hlo'.le,hhi'.le⟩
  obtain ⟨z,hz,hzc⟩ := hmem
  refine ⟨z,?_,hzc ▸ hcs⟩
  apply hεt
  have hzpos : 0<z := (hI hz).1
  have hzε : z<ε := lt_of_le_of_lt hz.2 (max_lt (hr.2.trans_le (min_le_left _ _)) (hq.2.trans_le (min_le_left _ _)))
  exact ⟨by rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hzpos]; exact hzε,hzpos⟩

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem average_increment_tends_zero (G : Game X I J) (rule : Rule) {M : ℝ}
    (_hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M) (x : X) :
    Tendsto (fun n => |G.average rule (n+1) x-G.average rule n x|) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (2*M)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => abs_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [Nat.cast_succ,Nat.cast_zero,Nat.cast_one,zero_add,mul_one] using G.average_age_bound rule hpay hn 1 x

/-- Both evaluations of the actual game have every intermediate
cluster value separately, once their endpoint subsequences are given. -/
theorem intermediate_evaluation_clusters (G : Game X I J) (rule : Rule) {M : ℝ}
    (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M) (x : X)
    (s t : ℕ→ℕ) (hs : StrictMono s) (ht : StrictMono t)
    (hlo : Tendsto (fun j => G.average rule (s j) x) atTop (𝓝 (1/2)))
    (hhi : Tendsto (fun j => G.average rule (t j) x) atTop (𝓝 1))
    (hdlo : Tendsto (fun j => G.discountValue rule (1/(s j:ℝ)) x) atTop (𝓝 (1/2)))
    (hdhi : Tendsto (fun j => G.discountValue rule (1/(t j:ℝ)) x) atTop (𝓝 1))
    (c : ℝ) (hc : 1/2≤c) (hc' : c≤1) :
    MapClusterPt c atTop (fun n => G.average rule n x) ∧
      MapClusterPt c (𝓝[>] (0:ℝ)) (fun r => G.discountValue rule r x) := by
  have ha : MapClusterPt (1/2:ℝ) atTop (fun n => G.average rule n x) :=
    hlo.mapClusterPt.of_comp hs.tendsto_atTop
  have hb : MapClusterPt (1:ℝ) atTop (fun n => G.average rule n x) :=
    hhi.mapClusterPt.of_comp ht.tendsto_atTop
  have invtop (u : ℕ→ℕ) (hu : StrictMono u) : Tendsto (fun j => 1/(u j:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop)
  have hda : MapClusterPt (1/2:ℝ) (𝓝[>] (0:ℝ)) (fun r => G.discountValue rule r x) :=
    hdlo.mapClusterPt.of_comp (invtop s hs)
  have hdb : MapClusterPt (1:ℝ) (𝓝[>] (0:ℝ)) (fun r => G.discountValue rule r x) :=
    hdhi.mapClusterPt.of_comp (invtop t ht)
  rcases hc.eq_or_lt with rfl|hc
  · exact ⟨ha,hda⟩
  rcases hc'.eq_or_lt with rfl|hc'
  · exact ⟨hb,hdb⟩
  exact ⟨sequence_intermediate_cluster ha hb hc hc' (G.average_increment_tends_zero rule hM hpay x),
    discount_intermediate_cluster (G.discountValue_continuousOn rule hM hpay x) hda hdb hc hc'⟩

end Game
end
end FiniteRange.Games
