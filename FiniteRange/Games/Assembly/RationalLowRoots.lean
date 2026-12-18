import FiniteRange.Games.Assembly.LineLowCharge
import FiniteRange.Games.Assembly.WeightedCenteredMarks

/-! L2. Positive probability of rational low roots at arbitrarily
small rates follows from the actual running-minimum charge. The
weighted marks decrease, so the conditional ergodic estimates suffice. -/
open Filter Set MeasureTheory Topology
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def RationalLowMark (F : ℚ→Ω→ℤ→ℝ) (a η ε : ℝ) (N : ℕ) (ω : Ω) (k : ℤ) : Prop :=
  ∃ θ : ℚ, 0<θ ∧ (θ:ℝ)<1/((N:ℝ)+1) ∧
    LowRoot (F θ ω) ε ((a-4*η)/(θ:ℝ)) k

omit [MeasurableSpace Ω] in
theorem rationalLowMark_antitone (F : ℚ→Ω→ℤ→ℝ) (a η ε : ℝ)
    {N K : ℕ} (hNK : N≤K) (ω : Ω) (k : ℤ)
    (hm : RationalLowMark F a η ε K ω k) :
    RationalLowMark F a η ε N ω k := by
  obtain ⟨θ,hθ,hθ',hroot⟩ := hm
  exact ⟨θ,hθ,hθ'.trans_le (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.succ_le_succ hNK)),hroot⟩

omit [IsProbabilityMeasure μ] in
theorem rationalLowMark_nullMeasurable (F : ℚ→Ω→ℤ→ℝ)
    (hF : ∀ θ : ℚ, 0<θ → ∀ k, AEMeasurable (fun ω => F θ ω k) μ)
    (a η ε : ℝ) (N : ℕ) (k : ℤ) :
    NullMeasurableSet {ω | RationalLowMark F a η ε N ω k} μ := by
  let Q := {θ : ℚ | 0<θ ∧ (θ:ℝ)<1/((N:ℝ)+1)}
  have he : {ω | RationalLowMark F a η ε N ω k}=
      ⋃ θ : Q, {ω | LowRoot (F θ.val ω) ε ((a-4*η)/(θ.val:ℝ)) k} := by
    ext ω
    constructor
    · rintro ⟨θ,hθ,hθ',hroot⟩
      exact mem_iUnion.mpr ⟨⟨θ,hθ,hθ'⟩,hroot⟩
    · intro h
      obtain ⟨θ,hθ⟩ := mem_iUnion.mp h
      exact ⟨θ.val,θ.property.1,θ.property.2,hθ⟩
  rw [he]
  apply NullMeasurableSet.iUnion
  intro θ
  let level := (a-4*η)/(θ.val:ℝ)
  have hlo : NullMeasurableSet {ω | F θ.val ω k<level} μ :=
    (hF θ.val θ.property.1 k).nullMeasurableSet_preimage measurableSet_Iio
  have hleft (z : ℤ) : NullMeasurableSet
      {ω | -ε*((k-z:ℤ):ℝ)≤F θ.val ω z-F θ.val ω k} μ :=
    ((hF θ.val θ.property.1 z).sub (hF θ.val θ.property.1 k)).nullMeasurableSet_preimage measurableSet_Ici
  have hright : {ω | LowRoot (F θ.val ω) ε level k}=
      {ω | F θ.val ω k<level} ∩ ⋂ z∈Iic k,
        {ω | -ε*((k-z:ℤ):ℝ)≤F θ.val ω z-F θ.val ω k} := by
    ext ω
    simp [LowRoot,mem_Iic]
  rw [hright]
  exact hlo.inter (NullMeasurableSet.biInter (Set.to_countable _) (fun z _ => hleft z))

theorem positive_rational_low_roots
    (T : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (F : ℚ→Ω→ℤ→ℝ) (K : Ω→ℤ→ℝ)
    {a η ε M : ℝ} (hη : 0<η) (hε : 0<ε) (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hmes : ∀ θ : ℚ, 0<θ → ∀ k, AEMeasurable (fun ω => F θ ω k) μ)
    (hstatF : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, F θ (shift k ω) x=F θ ω (x+k))
    (hstatK : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k))
    (hKi : Integrable (fun ω => K ω (-m)) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hbound : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M)
    (hcost : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, F θ ω x-F θ ω (x+m)≤K ω x)
    (hgap : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ), 0<θ ∧ (θ:ℝ)<t ∧
      |(r:ℝ)|≤C/(θ:ℝ) ∧ (θ:ℝ)*F θ ω r<a-5*η) :
    0<μ {ω | ∀ N : ℕ, RationalLowMark F a η ε N ω 0} := by
  classical
  by_contra! hzero
  have hzero' : μ {ω | ∀ N : ℕ, RationalLowMark F a η ε N ω 0}=0 := le_antisymm hzero bot_le
  have hno : ∀ᵐ ω ∂μ, ¬∀ N : ℕ, RationalLowMark F a η ε N ω 0 := by
    rw [ae_iff]
    simpa only [not_not,Set.setOf_mem_eq] using hzero'
  let W := fun ω => |K ω (-m)+ε*m|
  let f := fun N => {ω | RationalLowMark F a η ε N ω 0}.indicator W
  have hWi : Integrable W μ := (hKi.add (integrable_const _)).abs
  have hfi (N : ℕ) : Integrable (f N) μ :=
    hWi.indicator₀ (rationalLowMark_nullMeasurable F hmes a η ε N 0)
  have hn (ω : Ω) (N : ℕ) : 0≤f N ω := by
    by_cases h : RationalLowMark F a η ε N ω 0 <;> simp [f,h,W]
  have hb : ∀ᵐ ω ∂μ, ∀ N, f N ω≤W ω := Eventually.of_forall fun ω N => by
    by_cases h : RationalLowMark F a η ε N ω 0 <;> simp [f,h,W]
  have ha : ∀ᵐ ω ∂μ, Antitone (fun N => f N ω) := Eventually.of_forall fun ω N L hNL => by
    by_cases h : RationalLowMark F a η ε L ω 0
    · have hh := rationalLowMark_antitone F a η ε hNL ω 0 h
      simp [f,h,hh]
    · simpa only [f,Set.indicator_of_notMem (show ω∉{ω | RationalLowMark F a η ε L ω 0} from h)] using hn ω N
  have hl : ∀ᵐ ω ∂μ, Tendsto (fun N => f N ω) atTop (𝓝 0) := by
    filter_upwards [hno] with ω hw
    push Not at hw
    obtain ⟨N,hN⟩ := hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with L hNL
    have hL : ¬RationalLowMark F a η ε L ω 0 :=
      fun h => hN (rationalLowMark_antitone F a η ε hNL ω 0 h)
    simp [f,hL]
  have hsparse := weighted_centered_sparse T hT shift hpos hneg hX6 f W hWi hfi hn hb ha hl
  obtain ⟨ω,hsparse,hstatF,hstatK,hK,hbound,hcost,hgap⟩ :=
    (hsparse.and (hstatF.and (hstatK.and (hK.and (hbound.and (hcost.and hgap)))))).exists
  obtain ⟨δ,hδ,hcost⟩ := hcost
  obtain ⟨C,hC,hgap⟩ := hgap
  let A := (|a-4*η|+M+1)/ε
  have hA : 0<A := by dsimp [A]; positivity
  have hscale : a-4*η≤ -M+ε*A := by
    have he : ε*A=|a-4*η|+M+1 := by dsimp [A]; field_simp
    linarith only [he,le_abs_self (a-4*η)]
  let ρ := η/(2*(C+A+3))
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  obtain ⟨N,hN⟩ := hsparse ρ hρ
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hN
  let t := min δ (min 1 (min (1/((N:ℝ)+1)) ((C+A+1)/((R₀:ℝ)+1))))
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨θ,r,hθ,hθt,hr,hlow⟩ := hgap t ht
  have hθ0 : 0<(θ:ℝ) := by exact_mod_cast hθ
  have hθδ : (θ:ℝ)<δ := hθt.trans_le (min_le_left _ _)
  have hθ1 : (θ:ℝ)≤1 := hθt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθN : (θ:ℝ)<1/((N:ℝ)+1) :=
    hθt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hθR : (θ:ℝ)<(C+A+1)/((R₀:ℝ)+1) :=
    hθt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let R := ⌈(C+A+1)/(θ:ℝ)⌉₊
  obtain ⟨hR,hbudget,hcharge⟩ := line_low_charge (F θ ω) (K ω) hM hε hη hθ0 hθ1
    hA hC hscale (hbound θ hθ) hm hr hlow hK (hcost θ hθ hθδ)
  have hR₀' : R₀≤R := by
    have hh := (lt_div_iff₀ (by positivity : 0<(R₀:ℝ)+1)).mp hθR
    have hh' : (R₀:ℝ)+1<(C+A+1)/(θ:ℝ) := (lt_div_iff₀ hθ0).mpr (by linarith only [hh])
    exact_mod_cast (show (R₀:ℝ)≤(R:ℝ) by linarith only [hh',hR])
  have hweights (k : ℤ) :
      rootWeight (F θ ω) (K ω) ε ((a-4*η)/(θ:ℝ)) m k≤f N (shift k ω) := by
    unfold rootWeight
    split_ifs with hk
    · have hroot : RationalLowMark F a η ε N (shift k ω) 0 := by
        refine ⟨θ,hθ,hθN,?_⟩
        unfold LowRoot at hk ⊢
        constructor
        · simpa only [hstatF θ hθ k 0,zero_add] using hk.1
        · intro z hz
          rw [hstatF θ hθ k z,hstatF θ hθ k 0,zero_add]
          have hh := hk.2 (z+k) (by omega)
          have he : (k-(z+k):ℤ)=0-z := by omega
          rwa [he] at hh
      have hmem : shift k ω∈{ω | RationalLowMark F a η ε N ω 0} := hroot
      simp only [f,Set.indicator_of_mem hmem,W,hstatK k (-m)]
      rw [show -m+k=k-m by omega,abs_of_nonneg (add_nonneg (hK _) (mul_nonneg hε.le (by exact_mod_cast hm.le)))]
    · exact hn _ _
  have hsum := Finset.sum_le_sum (fun k _ => hweights k) (s:=Finset.Icc (-(R:ℤ)) (R:ℤ))
  have hsmall := hR₀ R hR₀'
  have htotal := hcharge.trans (hsum.trans hsmall)
  have hh := (div_le_iff₀ hθ0).mp htotal
  have hcost := mul_le_mul_of_nonneg_left hbudget hρ.le
  have hρeq : ρ*(C+A+3)=η/2 := by dsimp [ρ]; field_simp
  rw [hρeq] at hcost
  nlinarith only [hh,hcost,hη]

end
end FiniteRange.Games
