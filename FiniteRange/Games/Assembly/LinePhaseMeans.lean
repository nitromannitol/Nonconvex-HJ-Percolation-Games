import FiniteRange.Games.Assembly.LineCanonicalCost
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! L1/L5. Costs stationary only in an m-progression have uniformly
bounded first moments as soon as each of the m residue means is finite.
Fatou gives finite lower centered means on almost every sample; no
ergodicity of the extension is needed. -/
open Filter MeasureTheory Set
open scoped ENNReal BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem line_cost_uniform_means (T : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) {m : ℤ} (hm : 0<m)
    (K : Ω→ℤ→ℝ) (hstat : ∀ᵐ ω ∂μ, ∀ x, K (T ω) x=K ω (x+m))
    (hKi : ∀ x, 0≤x → x<m → Integrable (fun ω => K ω x) μ) :
    (∀ x, Integrable (fun ω => K ω x) μ) ∧
      ∃ B≥(0:ℝ), ∀ x, (∫ ω,K ω x ∂μ)≤B := by
  have hstat' : ∀ᵐ ω ∂μ, ∀ x, K (T.symm ω) x=K ω (x-m) := by
    filter_upwards [(hT.symm T).quasiMeasurePreserving.ae hstat] with ω hw x
    have hh := hw (x-m)
    rw [MeasurableEquiv.apply_symm_apply,sub_add_cancel] at hh
    exact hh.symm
  have hstep (x : ℤ) (hi : Integrable (fun ω => K ω x) μ) :
      Integrable (fun ω => K ω (x+m)) μ ∧ (∫ ω,K ω (x+m) ∂μ)=∫ ω,K ω x ∂μ := by
    have he := hstat.mono fun _ hw => hw x
    exact ⟨(hT.integrable_comp_of_integrable hi).congr he,
      (integral_congr_ae (Filter.EventuallyEq.symm he)).trans (hT.integral_comp' (fun ω => K ω x))⟩
  have hstep' (x : ℤ) (hi : Integrable (fun ω => K ω x) μ) :
      Integrable (fun ω => K ω (x-m)) μ ∧ (∫ ω,K ω (x-m) ∂μ)=∫ ω,K ω x ∂μ := by
    have he := hstat'.mono fun _ hw => hw x
    exact ⟨((hT.symm T).integrable_comp_of_integrable hi).congr he,
      (integral_congr_ae (Filter.EventuallyEq.symm he)).trans ((hT.symm T).integral_comp' (fun ω => K ω x))⟩
  have hplus (x : ℤ) (hi : Integrable (fun ω => K ω x) μ) (n : ℕ) :
      Integrable (fun ω => K ω (x+(n:ℤ)*m)) μ ∧
        (∫ ω,K ω (x+(n:ℤ)*m) ∂μ)=∫ ω,K ω x ∂μ := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have hh := hstep (x+(n:ℤ)*m) ih.1
      have he : x+((n+1:ℕ):ℤ)*m=x+(n:ℤ)*m+m := by push_cast; ring
      rw [he]
      exact ⟨hh.1,hh.2.trans ih.2⟩
  have hminus (x : ℤ) (hi : Integrable (fun ω => K ω x) μ) (n : ℕ) :
      Integrable (fun ω => K ω (x-(n:ℤ)*m)) μ ∧
        (∫ ω,K ω (x-(n:ℤ)*m) ∂μ)=∫ ω,K ω x ∂μ := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have hh := hstep' (x-(n:ℤ)*m) ih.1
      have he : x-((n+1:ℕ):ℤ)*m=x-(n:ℤ)*m-m := by push_cast; ring
      rw [he]
      exact ⟨hh.1,hh.2.trans ih.2⟩
  have hall (x : ℤ) : Integrable (fun ω => K ω x) μ ∧
      (∫ ω,K ω x ∂μ)=∫ ω,K ω (x%m) ∂μ := by
    let b := x%m
    have hb₀ : 0≤b := Int.emod_nonneg _ hm.ne'
    have hb₁ : b<m := Int.emod_lt_of_pos _ hm
    have hi := hKi b hb₀ hb₁
    have he : b+(x/m)*m=x := by rw [mul_comm]; exact Int.emod_add_mul_ediv _ _
    cases h : x/m with
    | ofNat n =>
      have hh := hplus b hi n
      have he' : b+(n:ℤ)*m=x := by rw [h] at he; exact he
      rwa [he'] at hh
    | negSucc n =>
      have hh := hminus b hi (n+1)
      have he' : b-((n+1:ℕ):ℤ)*m=x := by
        rw [h] at he
        rw [Int.negSucc_eq] at he
        push_cast
        linarith only [he]
      rwa [he'] at hh
  let S := Finset.Ico (0:ℤ) m
  let B := ∑ x∈S, |∫ ω,K ω x ∂μ|
  refine ⟨fun x => (hall x).1,B,Finset.sum_nonneg fun _ _ => abs_nonneg _,fun x => ?_⟩
  have hmem : x%m∈S := Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm⟩
  rw [(hall x).2]
  exact (le_abs_self _).trans (Finset.single_le_sum (f:=fun x => |∫ ω, K ω x ∂μ|) (fun _ _ => abs_nonneg _) hmem)

omit [IsProbabilityMeasure μ] in
theorem line_uniform_cost_lower_means (K : Ω→ℤ→ℝ)
    (hKi : ∀ x, Integrable (fun ω => K ω x) μ) (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    {B : ℝ} (hB : 0≤B) (hmean : ∀ x, (∫ ω,K ω x ∂μ)≤B) :
    ∀ᵐ ω ∂μ, ∃ C≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
      (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), K ω x)≤C*((R:ℝ)+1) := by
  let S := fun R : ℕ => Finset.Icc (-(R:ℤ)) (R:ℤ)
  let F := fun R : ℕ => fun ω => (∑ x∈S R,K ω x)/((R:ℝ)+1)
  have hFi (R : ℕ) : Integrable (F R) μ := by
    apply Integrable.div_const
    exact integrable_finsetSum _ fun x _ => hKi x
  have hFn (R : ℕ) : ∀ᵐ ω ∂μ, 0≤F R ω := by
    filter_upwards [hK] with ω hw
    exact div_nonneg (Finset.sum_nonneg fun x _ => hw x) (by positivity)
  have hFmean (R : ℕ) : (∫ ω,F R ω ∂μ)≤2*B := by
    have hcard : ((S R).card:ℝ)≤2*((R:ℝ)+1) := by
      have hh : (S R).card≤2*(R+1) := by dsimp [S]; rw [Int.card_Icc]; omega
      exact_mod_cast hh
    unfold F
    rw [integral_div,integral_finsetSum _ (fun x _ => hKi x)]
    apply (div_le_iff₀ (by positivity : 0<(R:ℝ)+1)).mpr
    calc
      _ ≤ ∑ _x∈S R,B := Finset.sum_le_sum fun x _ => hmean x
      _ = ((S R).card:ℝ)*B := by simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hcard hB]
  let G := fun R ω => ENNReal.ofReal (F R ω)
  have hG (R : ℕ) : AEMeasurable (G R) μ := (hFi R).aemeasurable.ennreal_ofReal
  have hGmean (R : ℕ) : (∫⁻ ω,G R ω ∂μ)≤ENNReal.ofReal (2*B) := by
    rw [show (∫⁻ ω,G R ω ∂μ)=(∫⁻ ω,ENNReal.ofReal (F R ω) ∂μ) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal (hFi R) (hFn R)]
    exact ENNReal.ofReal_le_ofReal (hFmean R)
  let L := fun ω => liminf (fun R => G R ω) atTop
  have hLm : AEMeasurable L μ := by
    simp only [L,liminf_eq_iSup_iInf_of_nat']
    exact AEMeasurable.iSup fun n => AEMeasurable.iInf fun i => hG (i+n)
  have hLmean : (∫⁻ ω,L ω ∂μ)≤ENNReal.ofReal (2*B) :=
    (lintegral_liminf_le' hG).trans (liminf_le_of_frequently_le' (Eventually.of_forall hGmean).frequently)
  have hLfin := ae_lt_top' hLm (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLmean)
  filter_upwards [hLfin] with ω hw
  let C := (L ω).toReal+1
  have hC : 0≤C := by dsimp [C]; positivity
  have hLt : L ω<ENNReal.ofReal C := by
    have he : ENNReal.ofReal (L ω).toReal=L ω := ENNReal.ofReal_toReal hw.ne
    rw [← he]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [C]; positivity)).mpr (by dsimp [C]; linarith)
  refine ⟨C,hC,?_⟩
  by_contra! hf
  have hnot : ∀ᶠ R : ℕ in atTop, C*((R:ℝ)+1)<∑ x∈S R,K ω x := hf
  have hge : ∀ᶠ R : ℕ in atTop, ENNReal.ofReal C≤G R ω := by
    filter_upwards [hnot] with R hR
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ (by positivity : 0<(R:ℝ)+1)).mpr hR.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp hge
  have hh : ENNReal.ofReal C≤⨅ R≥N,G R ω := le_iInf₂ hN
  have hLge : ENNReal.ofReal C≤L ω := by
    unfold L
    rw [liminf_eq_iSup_iInf_of_nat]
    exact hh.trans (le_iSup (fun N : ℕ => ⨅ R≥N,G R ω) N)
  exact hLt.not_ge hLge

omit [IsProbabilityMeasure μ] in
theorem line_phase_lower_means (T : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) {m : ℤ} (hm : 0<m)
    (K : Ω→ℤ→ℝ) (hstat : ∀ᵐ ω ∂μ, ∀ x, K (T ω) x=K ω (x+m))
    (hKi : ∀ x, 0≤x → x<m → Integrable (fun ω => K ω x) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x) :
    ∀ᵐ ω ∂μ, ∃ C≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
      (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), K ω x)≤C*((R:ℝ)+1) := by
  obtain ⟨hi,B,hB,hmean⟩ := line_cost_uniform_means T hT hm K hstat hKi
  exact line_uniform_cost_lower_means K hi hK hB hmean

end
end FiniteRange.Games
