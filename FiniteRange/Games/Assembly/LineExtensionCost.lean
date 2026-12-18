import FiniteRange.Games.Assembly.LinePhaseMeans

/-! L1/L5. Costs may live on an extension of the stationary field law.
The canonical rational supremum depends only on the field; its finite
lower centered means form a countable null-measurable event. Transfer
this event to the field law and use the weak-means theorem there. -/
open Filter MeasureTheory Set
open scoped ENNReal BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def CanonicalCostMeanEvent (F : ℚ→Ω'→ℤ→ℝ) (m : ℤ) : Set Ω' :=
  {ω | (∀ x, lineCanonicalCost F m ω x≠∞) ∧ ∃ B : ℕ, ∃ᶠ R : ℕ in atTop,
    (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), (lineCanonicalCost F m ω x).toReal)≤(B:ℝ)*((R:ℝ)+1)}

omit [IsProbabilityMeasure ν] in
theorem canonicalCostMeanEvent_nullMeasurable (F : ℚ→Ω'→ℤ→ℝ) (m : ℤ)
    (hmes : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) ν) :
    NullMeasurableSet (CanonicalCostMeanEvent F m) ν := by
  let X := lineCanonicalCost F m
  have hX (x : ℤ) : AEMeasurable (fun ω => X ω x) ν := by
    apply AEMeasurable.iSup
    intro θ
    exact ((hmes θ.val θ.property.1 x).sub (hmes θ.val θ.property.1 (x+m))).ennreal_ofReal
  have hfin : NullMeasurableSet {ω | ∀ x, X ω x≠∞} ν := by
    rw [show {ω | ∀ x, X ω x≠∞}=⋂ x : ℤ,{ω | X ω x≠∞} by ext; simp]
    apply NullMeasurableSet.iInter
    intro x
    exact (hX x).nullMeasurableSet_preimage (measurableSet_singleton (∞:ℝ≥0∞)).compl
  let E := fun (B R : ℕ) => {ω | (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), (X ω x).toReal)≤
    (B:ℝ)*((R:ℝ)+1)}
  have hE (B R : ℕ) : NullMeasurableSet (E B R) ν := by
    have hf : AEMeasurable (fun ω => ∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), (X ω x).toReal) ν :=
      Finset.aemeasurable_fun_sum _ fun x _ => (hX x).ennreal_toReal
    exact hf.nullMeasurableSet_preimage measurableSet_Iic
  have he : CanonicalCostMeanEvent F m=
      {ω | ∀ x,X ω x≠∞} ∩ ⋃ B : ℕ, ⋂ N : ℕ, ⋃ R : {r : ℕ // N≤r}, E B R.val := by
    ext ω
    simp only [CanonicalCostMeanEvent,mem_setOf_eq,mem_inter_iff,mem_iUnion,mem_iInter]
    constructor
    · rintro ⟨hfin,B,hfreq⟩
      refine ⟨hfin,B,fun N => ?_⟩
      obtain ⟨R,hR,hE⟩ := frequently_atTop.mp hfreq N
      exact ⟨⟨R,hR⟩,hE⟩
    · rintro ⟨hfin,B,hw⟩
      refine ⟨hfin,B,frequently_atTop.mpr fun N => ?_⟩
      obtain ⟨R,hR⟩ := hw N
      exact ⟨R.val,R.property,hR⟩
  rw [he]
  exact hfin.inter (NullMeasurableSet.iUnion fun B =>
    NullMeasurableSet.iInter fun N => NullMeasurableSet.iUnion fun R => hE B R.val)

omit [IsProbabilityMeasure ν] in
theorem line_positive_means_on_field_law (π : Ω→Ω') (hπ : MeasurePreserving π μ ν)
    (F : ℚ→Ω'→ℤ→ℝ) (m : ℤ) {M : ℝ} (hM : 0≤M)
    (hmes : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) ν)
    (hbound : ∀ᵐ ω ∂ν, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M)
    (K : Ω→ℤ→ℝ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hmean : ∀ᵐ ω ∂μ, ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
      (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), K ω x)≤B*((R:ℝ)+1))
    (hcost : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x,
      F θ (π ω) x-F θ (π ω) (x+m)≤K ω x) :
    0<ν {ω | ∃ δ>0, ∃ K : ℤ→ℝ,
      (∀ x, 0≤K x) ∧
      (∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x, F θ ω x-F θ ω (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), K x)≤B*((R:ℝ)+1)} := by
  let X := lineCanonicalCost F m
  let A := CanonicalCostMeanEvent F m
  have hA : NullMeasurableSet A ν := canonicalCostMeanEvent_nullMeasurable F m hmes
  have hAext : ∀ᵐ ω ∂μ, π ω∈A := by
    filter_upwards [hK,hmean,hcost,hπ.quasiMeasurePreserving.ae hbound] with ω hK hmean hc hb
    obtain ⟨B,hB,hmean⟩ := hmean
    obtain ⟨δ,hδ,hc⟩ := hc
    let C := 2*M/δ
    have hC : 0≤C := by dsimp [C]; positivity
    have hX (x : ℤ) : X (π ω) x≤ENNReal.ofReal (K ω x+C) := by
      apply iSup_le
      intro θ
      apply ENNReal.ofReal_le_ofReal
      have hθ : 0<(θ.val:ℝ) := by exact_mod_cast θ.property.1
      by_cases ht : (θ.val:ℝ)<δ
      · exact (hc θ.val θ.property.1 ht x).trans (le_add_of_nonneg_right hC)
      · have hh (y : ℤ) : |F θ.val (π ω) y|≤M/(θ.val:ℝ) := by
          have hh := hb θ.val θ.property.1 y
          rw [abs_mul,abs_of_pos hθ] at hh
          exact (le_div_iff₀ hθ).mpr (by linarith only [hh])
        have h₁ := (abs_le.mp (hh x)).2
        have h₂ := (abs_le.mp (hh (x+m))).1
        have h₃ := div_le_div_of_nonneg_left hM hδ (le_of_not_gt ht)
        dsimp [C]
        rw [mul_div_assoc]
        linarith only [h₁,h₂,h₃,hK x]
    have hfinite : ∀ x, X (π ω) x≠∞ := fun x => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hX x)
    obtain ⟨B',hB'⟩ := exists_nat_gt (B+2*C)
    refine ⟨hfinite,B',hmean.mono fun R hR => ?_⟩
    let S := Finset.Icc (-(R:ℤ)) (R:ℤ)
    have hcard : (S.card:ℝ)≤2*((R:ℝ)+1) := by
      have hh : S.card≤2*(R+1) := by dsimp [S]; rw [Int.card_Icc]; omega
      exact_mod_cast hh
    have hX' (x : ℤ) : (X (π ω) x).toReal≤K ω x+C := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hX x)
      rwa [ENNReal.toReal_ofReal (add_nonneg (hK x) hC)] at hh
    calc
      _ ≤ ∑ x∈S, (K ω x+C) := Finset.sum_le_sum fun x _ => hX' x
      _ = (∑ x∈S, K ω x)+(S.card:ℝ)*C := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_right hcard hC
        have h₂ := mul_le_mul_of_nonneg_right hB'.le (show 0≤(R:ℝ)+1 by positivity)
        nlinarith only [hR,h₁,h₂]
  have hAmass : ν A=1 := by
    have hnull : NullMeasurableSet A (μ.map π) := by rwa [hπ.map_eq]
    have he : π⁻¹' A=ᵐ[μ] (univ : Set Ω) := by
      filter_upwards [hAext] with ω hw
      exact propext (iff_of_true hw (mem_univ ω))
    rw [← hπ.map_eq,Measure.map_apply₀ hπ.measurable.aemeasurable hnull,measure_congr he,measure_univ]
  apply (show 0<ν A by rw [hAmass]; exact zero_lt_one).trans_le
  apply measure_mono
  rintro ω ⟨hfin,B,hfreq⟩
  refine ⟨1,one_pos,fun x => (X ω x).toReal,fun _ => ENNReal.toReal_nonneg,?_,
    (B:ℝ),Nat.cast_nonneg _,hfreq⟩
  intro θ hθ hθ' x
  by_cases hh : 0≤F θ ω x-F θ ω (x+m)
  · have hθ1 : θ<1 := by exact_mod_cast hθ'
    have hle : ENNReal.ofReal (F θ ω x-F θ ω (x+m))≤X ω x :=
      le_iSup (fun (r : {r : ℚ | 0<r ∧ r<1}) => ENNReal.ofReal (F r.val ω x-F r.val ω (x+m))) ⟨θ,hθ,hθ1⟩
    have he := ENNReal.toReal_mono (hfin x) hle
    rwa [ENNReal.toReal_ofReal hh] at he
  · exact (le_of_not_ge hh).trans ENNReal.toReal_nonneg

end
end FiniteRange.Games
