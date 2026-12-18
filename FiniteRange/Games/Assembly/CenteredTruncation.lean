import FiniteRange.Games.Assembly.WeightedCenteredMarks
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! L1. A positive-probability bound on centered averages of every
integer truncation of a stationary extended cost implies integrability
of its untruncated cost. The truncation averages at one typical sample
bound all expectations via X6. -/
open Filter Topology MeasureTheory
open scoped ENNReal BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem truncation_integrable (X : Ω→ℝ≥0∞) (hX : AEMeasurable X μ) (n : ℕ) :
    Integrable (fun ω => (min (X ω) (n:ℝ≥0∞)).toReal) μ := by
  apply Integrable.of_mem_Icc 0 (n:ℝ)
    ((hX.min aemeasurable_const).ennreal_toReal)
  exact Eventually.of_forall fun ω => ⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (X ω) (n:ℝ≥0∞))⟩

theorem lintegral_finite_of_truncations (X : Ω→ℝ≥0∞) (hX : AEMeasurable X μ)
    {B : ℝ} (hB : ∀ n : ℕ, (∫ ω, (min (X ω) (n:ℝ≥0∞)).toReal ∂μ)≤B) :
    (∫⁻ ω, X ω ∂μ)≠∞ := by
  let f := fun (n : ℕ) ω => min (X ω) (n:ℝ≥0∞)
  have hf (n : ℕ) : AEMeasurable (f n) μ := hX.min aemeasurable_const
  have hmono : ∀ᵐ ω ∂μ, Monotone (fun n => f n ω) := Eventually.of_forall fun ω a b hab =>
    min_le_min_left _ (by exact_mod_cast hab)
  have hsup (ω : Ω) : (⨆ n : ℕ, f n ω)=X ω := by
    apply le_antisymm (iSup_le fun _ => min_le_left _ _)
    by_cases h : X ω=∞
    · simp [f,h,ENNReal.iSup_natCast]
    obtain ⟨n,hn⟩ := exists_nat_gt (X ω).toReal
    have hh : X ω≤(n:ℝ≥0∞) :=
      (ENNReal.toReal_le_toReal h (ENNReal.natCast_ne_top n)).mp (by simpa using hn.le)
    rw [← min_eq_left hh]
    exact le_iSup (fun n => f n ω) n
  have hfi (n : ℕ) : (∫⁻ ω, f n ω ∂μ)≤ENNReal.ofReal B := by
    have hh := ENNReal.ofReal_le_ofReal (hB n)
    rw [ofReal_integral_eq_lintegral_ofReal (truncation_integrable X hX n)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)] at hh
    have he (ω : Ω) : ENNReal.ofReal (f n ω).toReal=f n ω :=
      ENNReal.ofReal_toReal (ne_of_lt ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)))
    change (∫⁻ ω, ENNReal.ofReal (f n ω).toReal ∂μ)≤ENNReal.ofReal B at hh
    simpa only [he] using hh
  have htotal : (∫⁻ ω, X ω ∂μ)≤ENNReal.ofReal B := by
    calc
      _ = ∫⁻ ω, ⨆ n : ℕ, f n ω ∂μ := by simp_rw [hsup]
      _ = ⨆ n : ℕ, ∫⁻ ω, f n ω ∂μ := lintegral_iSup' hf hmono
      _ ≤ _ := iSup_le hfi
  exact ne_of_lt (htotal.trans_lt ENNReal.ofReal_lt_top)

theorem stationary_cost_integrable_from_truncations
    (T : Ω→Ω) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ j : ℕ, T^[j]=shift (j:ℤ))
    (X : Ω→ℤ→ℝ≥0∞) (hX : AEMeasurable (fun ω => X ω 0) μ)
    (hstat : ∀ᵐ ω ∂μ, ∀ k x, X (shift k ω) x=X ω (x+k))
    (hpositive : 0<μ {ω | ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop, ∀ n : ℕ,
      (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), (min (X ω k) (n:ℝ≥0∞)).toReal)≤B*((R:ℝ)+1)}) :
    (∀ᵐ ω ∂μ, X ω 0≠∞) ∧ Integrable (fun ω => (X ω 0).toReal) μ := by
  let E := {ω | ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop, ∀ n : ℕ,
      (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), (min (X ω k) (n:ℝ≥0∞)).toReal)≤B*((R:ℝ)+1)}
  let f := fun (n : ℕ) ω => (min (X ω 0) (n:ℝ≥0∞)).toReal
  have hfi (n : ℕ) : Integrable (f n) μ := truncation_integrable _ hX n
  have hae := ae_all_iff.mpr (fun n => ergodic_average_ae hX6 T hT (f n) (hfi n))
  have hex : ∃ ω∈E, (∀ k x, X (shift k ω) x=X ω (x+k)) ∧
      ∀ n, Tendsto (fun R => ergodicAverage T (f n) R ω) atTop (𝓝 (∫ ω', f n ω' ∂μ)) := by
    by_contra h
    have hsub : ∀ᵐ ω ∂μ, ω∈E → ω∈(∅:Set Ω) := by
      filter_upwards [hae,hstat] with ω hw hs he
      exact (h ⟨ω,he,hs,hw⟩).elim
    have hz : μ E=0 := by
      have hle : μ E ≤ μ (∅:Set Ω) := measure_mono_ae (s:=E) (t:=∅) hsub
      simpa using hle
    exact (hpositive.ne' hz).elim
  obtain ⟨ω,hω,hs,hl⟩ := hex
  obtain ⟨B,hB,hfreq⟩ := hω
  have hmeans (n : ℕ) : (∫ ω', f n ω' ∂μ)≤B := by
    have htop : Tendsto (fun R : ℕ => R+1) atTop atTop :=
      tendsto_atTop_mono (fun R => Nat.le_succ R) tendsto_id
    apply le_of_tendsto_of_frequently ((hl n).comp htop)
    apply hfreq.mono
    intro R hR
    let P := (Finset.range (R+1)).image (fun j : ℕ => (j:ℤ))
    let g := fun k : ℤ => (min (X ω k) (n:ℝ≥0∞)).toReal
    have hP : P⊆Finset.Icc (-(R:ℤ)) (R:ℤ) := by
      intro k hk
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hP
      (fun k _ _ => show 0≤g k from ENNReal.toReal_nonneg)
    have he : (∑ k∈P, g k)=∑ j∈Finset.range (R+1), g (j:ℤ) := by
      unfold P
      apply Finset.sum_image
      intro x _ y _ hxy
      change (x:ℤ)=(y:ℤ) at hxy
      exact_mod_cast hxy
    rw [he] at hh
    have hsum := hh.trans (hR n)
    change ergodicAverage T (f n) (R+1) ω≤B
    unfold ergodicAverage
    apply (div_le_iff₀ (by positivity : 0<((R+1:ℕ):ℝ))).mpr
    simp_rw [hpos,f,hs,zero_add]
    rw [Nat.cast_succ]
    exact hsum
  have hfinite := lintegral_finite_of_truncations (fun ω => X ω 0) hX hmeans
  exact ⟨(ae_lt_top' hX hfinite).mono fun _ h => h.ne,
    integrable_toReal_of_lintegral_ne_top hX hfinite⟩

end
end FiniteRange.Games
