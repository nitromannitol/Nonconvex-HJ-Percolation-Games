import FiniteRange.Games.ProportionalTail
import FiniteRange.Games.BlockLimit
import FiniteRange.Games.Tilt

/-! O3: fixed-tolerance exponential horizon tails on proportional
balls transfer to arbitrary small discounts by a single block scale
m=floor(delta/rate) and the deterministic geometric-tail estimate. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

local instance (priority := 2000) discountTailMetric : MetricSpace (Site d) := euclideanMetric d
local instance (priority := 2000) discountTailPseudoMetric : PseudoMetricSpace (Site d) := (euclideanMetric d).toPseudoMetricSpace
local instance (priority := 2000) discountTailDist : Dist (Site d) := (euclideanMetric d).toPseudoMetricSpace.toDist

theorem eventual_fixed_tail_all_ages (E : ℕ → Site d → Set Ω) {c C : ℝ}
    (hc : 0<c) (hC : 0<C)
    (ht : ∀ᶠ n : ℕ in atTop, ∀ x, μ.real (E n x)≤C*Real.exp (-c*n)) :
    ∃ K : ℝ, 0<K ∧ ∀ n : ℕ, ∀ x, μ.real (E n x)≤K*Real.exp (-c*n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ht
  let K := C+Real.exp (c*N)
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n x
  by_cases hn : N≤n
  · exact (hN n hn x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
  · have h : 1≤Real.exp (c*N)*Real.exp (-c*n) := by
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      have hn' : (n:ℝ)≤N := by exact_mod_cast (le_of_not_ge hn)
      nlinarith
    exact measureReal_le_one.trans (h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le))

theorem proportional_discount_tail (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (p : Space d) (rule : Rule) (v : ℝ) (A : ℕ) {M D : ℝ} (hM : 0≤M)
    (hb : ∀ᵐ ω ∂μ, ∀ x i j, |(sampleGame q g ω p).reward x i j|≤M)
    (hD : ∀ i j, ‖embed (q i j)‖≤D) (hV : |v|≤M)
    (htail : ∀ ε>0, ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-v|}≤C*Real.exp (-c*n))
    {ε : ℝ} (hε : 0<ε) :
    ∃ c C rate₀ : ℝ, 0<c∧0<C∧0<rate₀∧∀ rate : ℝ, 0<rate → rate≤1 → rate≤rate₀ →
      μ.real {ω | ∃ x : Site d, dist (embed x) 0≤A/rate ∧
        ε< |(sampleGame q g ω p).discountValue rule rate x-v|}≤C*Real.exp (-c/rate) := by
  obtain ⟨δ,hδ,k,hk,hparams⟩ := Game.choose_block_parameters hM hε
  have hD₀ : 0≤D := (norm_nonneg (embed (q (Classical.choice inferInstance) (Classical.choice inferInstance)))).trans (hD _ _)
  obtain ⟨R,hR⟩ := exists_nat_gt (D*k+2*A/δ)
  obtain ⟨c,C,hc,hC,ht⟩ := htail (ε/2) (by positivity)
  obtain ⟨K,hK,hKtail⟩ := eventual_fixed_tail_all_ages (fun n x => {ω | ε/2< |(sampleGame q g ω p).average rule n x-v|}) hc hC ht
  obtain ⟨C',hC',hbox⟩ := proportional_horizon_tail q g p rule v R hc hK
    (ε := ε/2) (fun n _ x => hKtail n x)
  refine ⟨c*δ/4,C',δ/2,by positivity,hC',by positivity,?_⟩
  intro rate hr hr' hrate
  let m := ⌊δ/rate⌋₊
  have hm₁ : rate*(m:ℝ)≤δ := by
    have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hδ.le hr.le))
    linarith
  have hm₂ : δ/2≤rate*(m:ℝ) := by
    have h := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (δ/rate))
    change δ<((m:ℝ)+1)*rate at h
    linarith
  have hm : 0<m := by
    by_contra! h
    have he : m=0 := by omega
    rw [he,Nat.cast_zero,mul_zero] at hm₂
    linarith
  have hsub : ∀ᵐ ω ∂μ,
      ω∈{ω | ∃ x : Site d, dist (embed x) 0≤A/rate ∧
        ε< |(sampleGame q g ω p).discountValue rule rate x-v|} →
      ω∈{ω | ∃ y : Site d, dist (embed y) 0≤R*m ∧
        ε/2< |(sampleGame q g ω p).average rule m y-v|} := by
    filter_upwards [hb] with ω hω hbad
    obtain ⟨x,hx,hbad⟩ := hbad
    by_contra hno
    have hall (y : Site d) (hy : dist y x≤D*m*k) : |(sampleGame q g ω p).average rule m y-v|≤ε/2 := by
      apply le_of_not_gt
      intro he
      apply hno ⟨y,?_,he⟩
      have hA : A/rate≤2*A/δ*m := by
        apply (div_le_iff₀ hr).mpr
        have hh := mul_le_mul_of_nonneg_left hm₂ (by positivity : 0≤2*(A:ℝ)/δ)
        have he' : 2*(A:ℝ)/δ*(δ/2)=A := by field_simp
        rw [he'] at hh
        nlinarith
      have hdist := dist_triangle (embed y) (embed x) (0:Space d)
      change dist (embed y) (embed x)≤D*m*k at hy
      have hR' := mul_le_mul_of_nonneg_right hR.le (Nat.cast_nonneg (α := ℝ) m)
      nlinarith
    have hh := (sampleGame q g ω p).discountValue_blocks rule hr hr' hM hω
      (fun x i j => by change dist (embed (x+q i j)) (embed x)≤D; rw [move_length q]; exact hD i j)
      hm k v (show 0≤ε/2 by positivity) x hall
    have h₁ : 2*M*rate^2*(m:ℝ)^2*k≤2*M*δ^2*k := by
      have h := pow_le_pow_left₀ (show 0≤rate*(m:ℝ) by positivity) hm₁ 2
      nlinarith [mul_le_mul_of_nonneg_left h (show 0≤2*M*k by positivity)]
    have h₂ : (1-rate)^(m*k)*(M+|v|)≤2*M/(1+δ*k/2) := by
      have htail := geometric_tail_le_inv hr.le hr' (m*k)
      have hden : 1+δ*k/2≤1+rate*(m*k:ℕ) := by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hm₂ (Nat.cast_nonneg (α := ℝ) k)]
      have he := htail.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
      exact (mul_le_mul he (by linarith : M+|v|≤2*M) (by positivity) (by positivity)).trans_eq (by ring)
    change ε< |(sampleGame q g ω p).discountValue rule rate x-v| at hbad
    linarith
  have hp := hbox m hm
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans (hp.trans ?_)
  apply mul_le_mul_of_nonneg_left _ hC'.le
  apply Real.exp_le_exp.mpr
  have hmr : δ/(2*rate)≤m := by
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*rate)).mpr
    linarith
  have h := mul_le_mul_of_nonneg_left hmr hc.le
  rw [show -(c*δ/4)/rate= -(c*(δ/(2*rate)))/2 by ring]
  linarith

end
end FiniteRange.Games
