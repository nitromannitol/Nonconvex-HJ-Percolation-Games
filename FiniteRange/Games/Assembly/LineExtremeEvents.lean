import FiniteRange.Games.Assembly.RationalLowRoots

/-! L2. Frequent low values on a proportional line interval are a
countable event and invariant under every fixed shift after enlarging
the interval. Ergodicity upgrades positive probability to full
probability. Negating the profile gives the corresponding high event. -/
open Filter Set MeasureTheory Topology
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def LineFrequentLow (F : ℚ→Ω→ℤ→ℝ) (a : ℝ) (ω : Ω) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, ∃ (θ : ℚ) (x : ℤ), 0<θ ∧
    (θ:ℝ)<1/((N:ℝ)+1) ∧ |(x:ℝ)|≤(C:ℝ)/(θ:ℝ) ∧ (θ:ℝ)*F θ ω x<a

omit [IsProbabilityMeasure μ] in
theorem lineFrequentLow_nullMeasurable (F : ℚ→Ω→ℤ→ℝ)
    (hF : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) μ)
    (a : ℝ) : NullMeasurableSet {ω | LineFrequentLow F a ω} μ := by
  let Q := fun C N : ℕ => {v : ℚ×ℤ | 0<v.1 ∧ (v.1:ℝ)<1/((N:ℝ)+1) ∧
    |(v.2:ℝ)|≤(C:ℝ)/(v.1:ℝ)}
  have he : {ω | LineFrequentLow F a ω}=
      ⋃ C : ℕ, ⋂ N : ℕ, ⋃ v : Q C N, {ω | (v.val.1:ℝ)*F v.val.1 ω v.val.2<a} := by
    ext ω
    constructor
    · rintro ⟨C,hC⟩
      apply mem_iUnion.mpr
      refine ⟨C,mem_iInter.mpr (fun N => ?_)⟩
      obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
      exact mem_iUnion.mpr ⟨⟨(θ,x),hθ,hθ',hx⟩,hval⟩
    · intro hw
      obtain ⟨C,hC⟩ := mem_iUnion.mp hw
      refine ⟨C,fun N => ?_⟩
      obtain ⟨v,hv⟩ := mem_iUnion.mp (mem_iInter.mp hC N)
      exact ⟨v.val.1,v.val.2,v.property.1,v.property.2.1,v.property.2.2,hv⟩
  rw [he]
  apply NullMeasurableSet.iUnion
  intro C
  apply NullMeasurableSet.iInter
  intro N
  apply NullMeasurableSet.iUnion
  intro v
  exact ((hF v.val.1 v.property.1 v.val.2).const_mul (v.val.1:ℝ)).nullMeasurableSet_preimage measurableSet_Iio

private theorem line_radius_shift (x k : ℤ) (C : ℕ) {θ : ℝ}
    (hθ : 0<θ) (hθ' : θ≤1) (hx : |(x:ℝ)|≤(C:ℝ)/θ) :
    |((x+k:ℤ):ℝ)|≤((C+k.natAbs:ℕ):ℝ)/θ := by
  have he : (k.natAbs:ℝ)=|(k:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  rw [Int.cast_add,Nat.cast_add,he]
  apply (abs_add_le _ _).trans
  apply (le_div_iff₀ hθ).mpr
  have hh := (le_div_iff₀ hθ).mp hx
  have hk := mul_le_mul_of_nonneg_right hθ' (abs_nonneg (k:ℝ))
  nlinarith only [hh,hk]

omit [MeasurableSpace Ω] in
theorem lineFrequentLow_shift (F : ℚ→Ω→ℤ→ℝ) (ω ω' : Ω) (k : ℤ)
    (hshift : ∀ θ : ℚ, 0<θ → ∀ x, F θ ω' x=F θ ω (x+k)) (a : ℝ) :
    LineFrequentLow F a ω' ↔ LineFrequentLow F a ω := by
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C+k.natAbs,fun N => ?_⟩
    obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
    have hθ0 : 0<(θ:ℝ) := by exact_mod_cast hθ
    have hθ1 : (θ:ℝ)≤1 := hθ'.le.trans
      ((one_div_le_one_div_of_le zero_lt_one (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (1:ℝ)≤(N:ℝ)+1)).trans_eq (by norm_num))
    rw [hshift θ hθ] at hval
    exact ⟨θ,x+k,hθ,hθ',line_radius_shift x k C hθ0 hθ1 hx,hval⟩
  · rintro ⟨C,hC⟩
    refine ⟨C+(-k).natAbs,fun N => ?_⟩
    obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
    have hθ0 : 0<(θ:ℝ) := by exact_mod_cast hθ
    have hθ1 : (θ:ℝ)≤1 := hθ'.le.trans
      ((one_div_le_one_div_of_le zero_lt_one (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (1:ℝ)≤(N:ℝ)+1)).trans_eq (by norm_num))
    refine ⟨θ,x-k,hθ,hθ',by simpa only [sub_eq_add_neg] using line_radius_shift x (-k) C hθ0 hθ1 hx,?_⟩
    rwa [hshift θ hθ,sub_add_cancel]

omit [IsProbabilityMeasure μ] in
theorem lineFrequentLow_full (F : ℚ→Ω→ℤ→ℝ) (T : Ω→Ω) (hT : Ergodic T μ) (k : ℤ)
    (hF : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) μ)
    (hstat : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, F θ (T ω) x=F θ ω (x+k))
    (a : ℝ) (hpos : 0<μ {ω | LineFrequentLow F a ω}) :
    ∀ᵐ ω ∂μ, LineFrequentLow F a ω := by
  let S := {ω | LineFrequentLow F a ω}
  have hS : NullMeasurableSet S μ := lineFrequentLow_nullMeasurable F hF a
  have hInv : T⁻¹' S=ᵐ[μ] S := by
    filter_upwards [hstat] with ω hw
    exact propext (lineFrequentLow_shift F ω (T ω) k hw a)
  rcases hT.quasiErgodic.ae_mem_or_ae_notMem₀ hS hInv with h|h
  · exact h
  · have hz : μ S=0 := by
      rw [ae_iff] at h
      simpa only [not_not,Set.setOf_mem_eq] using h
    exact (hpos.ne' hz).elim

omit [MeasurableSpace Ω] in
theorem lineFrequentLow_gap (F : ℚ→Ω→ℤ→ℝ) (a : ℝ) (ω : Ω)
    (h : LineFrequentLow F a ω) :
    ∃ C≥(0:ℝ), ∀ t>0, ∃ (θ : ℚ) (x : ℤ), 0<θ ∧ (θ:ℝ)<t ∧
      |(x:ℝ)|≤C/(θ:ℝ) ∧ (θ:ℝ)*F θ ω x<a := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,Nat.cast_nonneg _,fun t ht => ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  have hh : 1/((N:ℝ)+1)<t := by
    apply (div_lt_iff₀ (by positivity : 0<(N:ℝ)+1)).mpr
    have h := (div_lt_iff₀ ht).mp hN
    nlinarith only [h,ht]
  obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
  exact ⟨θ,x,hθ,hθ'.trans hh,hx,hval⟩

end
end FiniteRange.Games
