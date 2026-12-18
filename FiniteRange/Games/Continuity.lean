import FiniteRange.Games.Discount
import Mathlib.Order.Filter.Finite

/-! S1: continuity of the normalized discounted evaluations for positive
discount rates, including the endpoint rate one. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem tendsto_matrixValue {Z : Type*} {l : Filter Z} (rule : Rule)
    {f : Z → I → J → ℝ} {g : I → J → ℝ}
    (hf : ∀ i j, Tendsto (fun z => f z i j) l (𝓝 (g i j))) :
    Tendsto (fun z => matrixValue rule (f z)) l (𝓝 (matrixValue rule g)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hentry : ∀ᶠ z in l, ∀ i j, |f z i j-g i j| < ε/2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hf i j)) (ε/2) (by linarith)
  filter_upwards [hentry] with z hz
  rw [Real.dist_eq]
  exact (matrixValue_abs_sub_le rule (fun i j => (hz i j).le)).trans_lt (by linarith)

namespace Game

variable {X : Type*} (G : Game X I J)

theorem discountTrunc_tendsto_rate {Z : Type*} {l : Filter Z} (rule : Rule)
    {r : Z → ℝ} {rate : ℝ} (hrate : Tendsto r l (𝓝 rate)) (n : ℕ) (x : X) :
    Tendsto (fun z => G.discountTrunc rule (r z) n x) l (𝓝 (G.discountTrunc rule rate n x)) := by
  induction n generalizing x with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    apply tendsto_matrixValue
    intro i j
    have hcont : Tendsto (fun z => (1-r z)*G.discountTrunc rule (r z) n (G.next x i j)) l
        (𝓝 ((1-rate)*G.discountTrunc rule rate n (G.next x i j))) :=
      (tendsto_const_nhds.sub hrate).mul (ih _)
    exact (hrate.mul_const (G.reward x i j)).add hcont

theorem discountValue_tendsto_rate {Z : Type*} {l : Filter Z} (rule : Rule)
    {r : Z → ℝ} {rate : ℝ} (hrate : Tendsto r l (𝓝 rate))
    (hr : 0 < rate) (hr' : rate ≤ 1) (hvalid : ∀ᶠ z in l, 0 < r z ∧ r z ≤ 1)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    Tendsto (fun z => G.discountValue rule (r z) x) l (𝓝 (G.discountValue rule rate x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (1-rate/2)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1-rate/2)
      (by linarith : 1-rate/2 < 1)).mul_const M
  obtain ⟨N,hN⟩ := ((tendsto_order.mp ht).2 (ε/3) (by linarith)).exists
  have hnear : ∀ᶠ z in l, rate/2 ≤ r z :=
    (hrate.eventually (eventually_ge_nhds (by linarith : rate/2 < rate)))
  have htrunc := (Metric.tendsto_nhds.mp (G.discountTrunc_tendsto_rate rule hrate N x))
    (ε/3) (by linarith)
  filter_upwards [hvalid,hnear,htrunc] with z hz hnear htrunc
  have ht₁ := G.discountValue_tail rule hz.1 hz.2 hM hpay N x
  have ht₂ := G.discountValue_tail rule hr hr' hM hpay N x
  have hpow₁ := pow_le_pow_left₀ (sub_nonneg.mpr hz.2) (by linarith : 1-r z ≤ 1-rate/2) N
  have hpow₂ := pow_le_pow_left₀ (sub_nonneg.mpr hr') (by linarith : 1-rate ≤ 1-rate/2) N
  have ht₁' := ht₁.trans_lt ((mul_le_mul_of_nonneg_right hpow₁ hM).trans_lt hN)
  have ht₂' := ht₂.trans_lt ((mul_le_mul_of_nonneg_right hpow₂ hM).trans_lt hN)
  rw [Real.dist_eq] at htrunc ⊢
  have htriangle : |G.discountValue rule (r z) x - G.discountValue rule rate x| ≤
      |G.discountValue rule (r z) x-G.discountTrunc rule (r z) N x| +
        |G.discountTrunc rule (r z) N x-G.discountTrunc rule rate N x| +
        |G.discountValue rule rate x-G.discountTrunc rule rate N x| := by
    rw [show G.discountValue rule (r z) x - G.discountValue rule rate x =
      (G.discountValue rule (r z) x-G.discountTrunc rule (r z) N x +
        (G.discountTrunc rule (r z) N x-G.discountTrunc rule rate N x)) -
        (G.discountValue rule rate x-G.discountTrunc rule rate N x) by ring]
    exact (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  linarith

theorem discountValue_continuousOn (rule : Rule) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    ContinuousOn (fun rate => G.discountValue rule rate x) (Set.Ioc 0 1) := by
  intro rate hrate
  apply G.discountValue_tendsto_rate rule (tendsto_id.mono_left nhdsWithin_le_nhds) hrate.1 hrate.2
  · exact self_mem_nhdsWithin
  · exact hM
  · exact hpay

end Game
end
end FiniteRange.Games
