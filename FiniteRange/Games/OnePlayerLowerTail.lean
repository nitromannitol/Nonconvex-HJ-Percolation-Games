import FiniteRange.Games.BlockConcentration

/-! O2: any feasible fixed nonzero endpoint block with expected reward
per turn close to the limit gives the exponential lower tail by
concatenation and the separated-residue block estimate. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem onePlayer_lower_tail (q : A → Site d) (g : Ω → Site d → A → ℝ)
    (hg : Measurable g) (hs : Stationary μ (fun ω y i (_ : Unit) => g ω y i))
    (hd : FiniteRangeDependence (fun y z => dist (embed y) (embed z)) μ
      (fun ω y i (_ : Unit) => g ω y i))
    {B v : ℝ} (hB : 0<B) (hv : v≤B)
    (hpay : ∀ᵐ ω ∂μ, ∀ y i, 0≤g ω y i∧g ω y i≤B)
    (happrox : ∀ ε>0, ∃ m : ℕ, 0<m ∧ ∃ z : Site d, z≠0 ∧
      (∃ w : List A, w.length=m ∧ pathDisplacement q w=z) ∧
      v-ε<(∫ ω, endpointBlock q m z (g ω) 0 ∂μ))
    (rule : Rule) {ε : ℝ} (hε : 0<ε) :
    ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | (singlePlayerGame q (g ω)).average rule n x<v-ε}≤C*Real.exp (-c*n) := by
  classical
  obtain ⟨m,hm,z,hz,hfeas,hmean⟩ := happrox (ε/4) (by positivity)
  let a := ∫ ω, endpointBlock q m z (g ω) 0 ∂μ
  have ha : v-ε/4<a := hmean
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨k,C,hk,hC,htail⟩ := endpointBlock_sum_tail q m z hz hfeas g hg hs hd hB hpay
    (η := ε/2) (by positivity)
  refine ⟨k/(2*m),C,by positivity,hC,?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (4*B*m/ε)
  filter_upwards [eventually_ge_atTop (max (2*m) N)] with n hn x
  let j := n/m
  have hjn : j*m≤n := Nat.div_mul_le_self _ _
  have hjr : n<j*m+m := by
    have h := Nat.mod_lt n hm
    have h' := Nat.mod_add_div n m
    change n < n/m*m+m
    rw [mul_comm m (n/m)] at h'
    omega
  have hj : 0<j := Nat.div_pos (by omega) hm
  have hnR : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hjnR : ((j*m:ℕ):ℝ)≤n := by exact_mod_cast hjn
  have hdiff : (n:ℝ)-(j*m:ℕ)≤m := by
    have h : (n:ℝ)≤((j*m:ℕ):ℝ)+m := by exact_mod_cast hjr.le
    linarith
  have herr : B*((n:ℝ)-(j*m:ℕ))≤ε*n/4 := by
    have hh := mul_le_mul_of_nonneg_left hdiff hB.le
    have hNN : 4*B*m/ε<(n:ℝ) := hN.trans_le (by exact_mod_cast (show N≤n by omega))
    have hN' := (div_lt_iff₀ hε).mp hNN
    linarith
  let S (ω : Ω) := ∑ k∈Finset.range j, (endpointBlock q m z (g ω) (x+k • z)-a)
  have hsub : ∀ᵐ ω ∂μ, ω∈{ω | (singlePlayerGame q (g ω)).average rule n x<v-ε} →
      ω∈{ω | ε/2*j< |S ω|} := by
    filter_upwards [hpay] with ω hω hbad
    have hblock := endpoint_block_total_lower q (g ω) (fun y i => (hω y i).1) m z x hfeas rule j n hjn
    have hsum : (m:ℝ)*S ω=
      (∑ k∈Finset.range j, endpointTotal q (shiftField (x+k • z) (g ω)) m 0 z)-(j*m:ℕ)*a := by
      dsimp [S,endpointBlock]
      rw [Finset.mul_sum]
      have he (i : ℕ) : (m:ℝ)*(endpointTotal q (shiftField (x+i • z) (g ω)) m 0 z/m-a)=
          endpointTotal q (shiftField (x+i • z) (g ω)) m 0 z-m*a := by field_simp
      simp_rw [he]
      rw [Finset.sum_sub_distrib]
      simp
      push_cast
      ring
    change (singlePlayerGame q (g ω)).total rule n x/n<v-ε at hbad
    have hbad' := (div_lt_iff₀ hnR).mp hbad
    have hJ : (0:ℝ)<(j*m:ℕ) := by exact_mod_cast Nat.mul_pos hj hm
    have h₁ := mul_lt_mul_of_pos_right ha hJ
    have h₂ := mul_le_mul_of_nonneg_right (show v-ε/4≤B by linarith)
      (sub_nonneg.mpr hjnR)
    have hneg : (m:ℝ)*S ω< -(ε/2)*((j*m:ℕ):ℝ) := by
      rw [hsum]
      nlinarith [hblock,hbad',h₁,h₂,herr,mul_le_mul_of_nonneg_left hjnR hε.le]
    have hn' : S ω< -(ε/2)*j := by
      apply (lt_of_mul_lt_mul_left ?_ hmR.le)
      push_cast at hneg
      nlinarith
    exact (lt_of_lt_of_le (show ε/2*j< -S ω by linarith) (neg_le_abs _))
  have hprob := htail x j
  have hle : μ.real {ω | (singlePlayerGame q (g ω)).average rule n x<v-ε}≤C*Real.exp (-k*j) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans hprob
  apply hle.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  have hnm : m≤j*m := Nat.le_mul_of_pos_left _ hj
  have hjbound : (n:ℝ)≤2*((j*m:ℕ):ℝ) := by
    have h : n≤2*(j*m) := by omega
    exact_mod_cast h
  have hratio : (n:ℝ)/(2*m)≤j := by
    apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*m)).mpr
    push_cast at hjbound
    nlinarith
  have hh := mul_le_mul_of_nonneg_left hratio hk.le
  rw [show -(k/(2*m))*(n:ℝ)= -(k*(n/(2*m))) by ring]
  linarith

end
end FiniteRange.Games
