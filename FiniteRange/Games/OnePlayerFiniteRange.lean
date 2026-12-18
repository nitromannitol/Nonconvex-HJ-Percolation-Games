import FiniteRange.Games.OnePlayerLowerTail
import FiniteRange.Games.OnePlayerUpperTail
import FiniteRange.Games.ProportionalTail
import FiniteRange.Games.Stationarity

/-! O2/O3: the complete finite-range singleton-player horizon argument.
Canonical ergodicity and X14 yield the deterministic expected endpoint
supremum, and the two actual exponential estimates give uniform
proportional-ball convergence by the finite lattice union bound. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

universe u

variable {Ω : Type*} {A : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem singlePlayer_sampleGame (q : A → Site d) (g : Ω → Site d → A → ℝ) (ω : Ω) :
    sampleGame (fun i (_ : Unit) => q i) (fun ω x i (_ : Unit) => g ω x i) ω 0 =
      singlePlayerGame q (g ω) := by
  have hz (x : Site d) : linearPotential (0:Space d) x=0 := by
    change @inner ℝ (Space d) _ 0 (embed x)=0
    simp
  simp [sampleGame,singlePlayerGame,latticeGame,hz]

theorem onePlayer_finiteRange_horizon (q : A → Site d) (hmove : ∃ i, q i≠0)
    (g : Ω → Site d → A → ℝ) (hg : Measurable g)
    (hs : Stationary μ (fun ω y i (_ : Unit) => g ω y i))
    (hd : FiniteRangeDependence (fun y z => dist (embed y) (embed z)) μ
      (fun ω y i (_ : Unit) => g ω y i))
    {B : ℝ} (hB : 0<B) (hpay : ∀ᵐ ω ∂μ, ∀ y i, 0≤g ω y i∧g ω y i≤B)
    (hX14 : X14Subadditive (μ.map g)) (hX15 : X15SelfBounding.{0,u} μ) (rule : Rule) :
    ∃ v : ℝ, 0≤v ∧ v≤B ∧
      (∀ ε>0, ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |(singlePlayerGame q (g ω)).average rule n x-v|}≤C*Real.exp (-c*n)) ∧
      (∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
        dist (embed x) 0≤D*n → |(singlePlayerGame q (g ω)).average rule n x-v|≤ε) := by
  classical
  let ν := μ.map g
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hpay' : ∀ᵐ f ∂ν, ∀ y i, 0≤f y i∧f y i≤B := by
    apply (ae_map_iff hg.aemeasurable ?_).mpr hpay
    have hset : {f : Site d → A → ℝ | ∀ y i, 0≤f y i∧f y i≤B}=
      ⋂ y, ⋂ i, {f : Site d → A → ℝ | 0≤f y i∧f y i≤B} := by ext f; simp
    rw [hset]
    apply MeasurableSet.iInter
    intro y
    apply MeasurableSet.iInter
    intro i
    have hentry : Measurable (fun f : Site d → A → ℝ => f y i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply y)
    exact (measurableSet_le measurable_const hentry).inter (measurableSet_le hentry measurable_const)
  obtain ⟨v,hv,hvB,hlim,hupper,happrox⟩ := onePlayer_expected_segment_sup ν q rule hB.le hpay' hmove
    (canonical_scalar_shift_preserving g hg hs) (canonical_scalar_shift_ergodic g hg hs hd) hX14
  have hc : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun n => (singlePlayerGame q (g ω)).average rule n x) atTop (𝓝 v) :=
    ae_of_ae_map hg.aemeasurable hlim
  have hdpos : 0<d := by
    by_contra! hn
    have hd₀ : d=0 := by omega
    subst d
    obtain ⟨i,hi⟩ := hmove
    exact hi (Subsingleton.elim _ _)
  have hlowerApprox (ε : ℝ) (hε : 0<ε) : ∃ m : ℕ, 0<m ∧ ∃ z : Site d, z≠0 ∧
      (∃ w : List A, w.length=m ∧ pathDisplacement q w=z)∧
        v-ε<(∫ ω, endpointBlock q m z (g ω) 0 ∂μ) := by
    obtain ⟨s,hs,j,hj,hjmean⟩ := happrox ε hε
    have hcard : 0<s.card := by
      by_contra! h
      have he : s=0 := Multiset.card_eq_zero.mp (by omega)
      exact hs (by simp [he,templateDisplacement])
    let m := j*s.card
    let z := j • templateDisplacement q s
    have hz : z≠0 := by
      intro hz'
      apply hs
      funext i
      have h := congrArg (fun x : Site d => x i) hz'
      change (j:ℤ)*templateDisplacement q s i=0 at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hj.ne')
    let w := (j • s).toList
    have hw : (w:Multiset A)=j • s := Multiset.coe_toList _
    refine ⟨m,Nat.mul_pos hj hcard,z,hz,⟨w,?_,?_⟩,?_⟩
    · rw [← Multiset.coe_card,hw,template_card_nsmul]
    · change templateDisplacement q (w:Multiset A)=_
      rw [hw,templateDisplacement_nsmul]
    · rw [show (∫ ω, endpointBlock q m z (g ω) 0 ∂μ)=∫ f, segmentAverage q f 0 s j ∂ν by
          rw [show ν=μ.map g by rfl,integral_map hg.aemeasurable (segmentAverage_measurable q s j).aemeasurable.aestronglyMeasurable]
          have he (f : Site d → A → ℝ) : shiftField (0:Site d) f=f := by funext y i; simp [shiftField]
          simp [endpointBlock,segmentAverage,he,m,z]]
      exact hjmean
  have ht (ε : ℝ) (hε : 0<ε) : ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |(singlePlayerGame q (g ω)).average rule n x-v|}≤C*Real.exp (-c*n) := by
    obtain ⟨ku,Cu,hku,hCu,hu⟩ := onePlayer_upper_tail_at_site q g hg hdpos hB hv hpay rule hd hc hX15 0 hε
    obtain ⟨kl,Cl,hkl,hCl,hl⟩ := onePlayer_lower_tail q g hg hs hd hB hvB hpay hlowerApprox rule hε
    let k := min ku kl
    have hk : 0<k := lt_min hku hkl
    refine ⟨k,Cu+Cl,hk,add_pos hCu hCl,?_⟩
    filter_upwards [hu,hl] with n hnu hnl x
    let U (x : Site d) := {ω | v+ε<(singlePlayerGame q (g ω)).average rule n x}
    let L := {ω | (singlePlayerGame q (g ω)).average rule n x<v-ε}
    have hUeq : μ.real (U x)=μ.real (U 0) := by
      have hm : Measurable (fun ω y i (_ : Unit) => g ω y i) :=
        measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun _ =>
          (measurable_pi_apply i).comp ((measurable_pi_apply y).comp hg)
      have hh := average_stationary μ (fun i (_ : Unit) => q i)
        (fun ω y i (_ : Unit) => g ω y i) hm hs 0 rule n 0 x
      simp_rw [singlePlayer_sampleGame,zero_add] at hh
      have he := hh.measure_mem_eq (s := Set.Ioi (v+ε)) measurableSet_Ioi
      exact congrArg ENNReal.toReal he.symm
    have hsub : {ω | ε< |(singlePlayerGame q (g ω)).average rule n x-v|}⊆U x∪L := by
      intro ω hw
      change ε< |(singlePlayerGame q (g ω)).average rule n x-v| at hw
      rcases lt_abs.mp hw with h|h
      · exact Or.inl (by change v+ε<(singlePlayerGame q (g ω)).average rule n x; linarith)
      · exact Or.inr (by change (singlePlayerGame q (g ω)).average rule n x<v-ε; linarith)
    have heU : Real.exp (-ku*n)≤Real.exp (-k*n) := Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right (min_le_left ku kl) (Nat.cast_nonneg (α := ℝ) n)
      linarith)
    have heL : Real.exp (-kl*n)≤Real.exp (-k*n) := Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right (min_le_right ku kl) (Nat.cast_nonneg (α := ℝ) n)
      linarith)
    calc
      _ ≤ μ.real (U x∪L) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ μ.real (U x)+μ.real L := measureReal_union_le _ _
      _ ≤ Cu*Real.exp (-ku*n)+Cl*Real.exp (-kl*n) := by rw [hUeq]; exact add_le_add hnu (hnl x)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left heU hCu.le,mul_le_mul_of_nonneg_left heL hCl.le]
  refine ⟨v,hv,hvB,ht,?_⟩
  have h := uniform_horizon_ae_from_exp (fun i (_ : Unit) => q i)
    (fun ω y i (_ : Unit) => g ω y i) 0 rule v (by simpa only [singlePlayer_sampleGame] using ht)
  simpa only [singlePlayer_sampleGame] using h

end
end FiniteRange.Games
