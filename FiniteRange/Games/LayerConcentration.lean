import FiniteRange.Games.ColoredConcentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! O1: conditional chord estimate, then the actual Doob martingale
exponential estimate for a finite revealing filtration. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional Hoeffding's lemma for a bounded centered increment.
The scalar chord inequality and linearity of conditional expectation
prove it for arbitrary underlying probability spaces. -/
theorem conditional_chord {m : MeasurableSpace Ω} (hm : m≤mΩ)
    (X : Ω → ℝ) (hX : Integrable X μ) {L : ℝ} (hL : 0<L)
    (hb : ∀ᵐ ω ∂μ, |X ω|≤L) (hc : μ[X | m] =ᵐ[μ] fun _ => 0) (t : ℝ) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (t*X ω) | m]) ω≤Real.exp ((L*t)^2/2) := by
  let C := Real.cosh (L*t)
  let S := Real.sinh (L*t)/L
  have hi := integrable_exp_mul_of_mem_Icc (t := t) hX.aemeasurable
    (hb.mono fun ω h => abs_le.mp h)
  have hsi : Integrable (fun ω => S*X ω) μ := hX.const_mul S
  have hline : ∀ᵐ ω ∂μ, Real.exp (t*X ω)≤C+S*X ω := by
    filter_upwards [hb] with ω hω
    have ht : |X ω/L|≤1 := by rw [abs_div,abs_of_pos hL]; exact (div_le_one hL).mpr hω
    have h := Real.exp_mul_le_cosh_add_mul_sinh ht (L*t)
    have he : X ω/L*(L*t)=t*X ω := by field_simp
    have hr : X ω/L*Real.sinh (L*t)=S*X ω := by dsimp [S]; ring
    rw [he,hr] at h
    exact h
  have hm' := condExp_mono (m := m) hi ((integrable_const C).add hsi) hline
  have ha := condExp_add (μ := μ) (integrable_const C) hsi m
  have hs := condExp_smul (μ := μ) S X m
  filter_upwards [hm',ha,hs,hc] with ω hω ha hs hc
  change (μ[fun ω => Real.exp (t*X ω) | m]) ω≤(μ[(fun _ => C)+(fun ω => S*X ω) | m]) ω at hω
  rw [ha,condExp_const hm] at hω
  change (μ[fun ω => S*X ω | m]) ω = S*(μ[X | m]) ω at hs
  change (μ[fun ω => Real.exp (t*X ω) | m]) ω≤C+(μ[fun ω => S*X ω | m]) ω at hω
  rw [hs,hc,mul_zero,add_zero] at hω
  exact hω.trans (Real.cosh_le_exp_half_sq _)

/-- The genuine conditional means of the same bounded evaluation form a
martingale. If deletion gives uniform bounds on its increments, the
centered evaluation has a sub-Gaussian mgf. -/
theorem bounded_reveal_subGaussian (F : Ω → ℝ) (hF : Integrable F μ)
    {M L : ℝ} (hM : 0≤M) (hL : 0<L) (hb : ∀ᵐ ω ∂μ, |F ω|≤M)
    (m : ℕ → MeasurableSpace Ω) (hle : ∀ k, m k≤mΩ) (hmono : Monotone m)
    (N : ℕ) (hm0 : m 0=⊥) (hmN : StronglyMeasurable[m N] F)
    (hjump : ∀ k<N, ∀ᵐ ω ∂μ, |(μ[F | m (k+1)]) ω-(μ[F | m k]) ω|≤L) :
    HasSubgaussianMGF (fun ω => F ω-∫ y, F y ∂μ) ⟨(N:ℝ)*L^2,by positivity⟩ μ := by
  let A := ∫ y, F y ∂μ
  let C := fun k ω => (μ[F | m k]) ω-A
  have hi (k : ℕ) : Integrable (C k) μ := integrable_condExp.sub (integrable_const A)
  have hmeas (k : ℕ) : StronglyMeasurable[m k] (C k) := stronglyMeasurable_condExp.sub stronglyMeasurable_const
  have hbound (k : ℕ) : ∀ᵐ ω ∂μ, |C k ω|≤M+|A| := by
    filter_upwards [ae_bdd_abs_condExp_of_ae_bdd_abs (m := m k) hb] with ω hω
    change |(μ[F | m k]) ω-A|≤_
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add_left hω _)
  have hExp (k : ℕ) (t : ℝ) : Integrable (fun ω => Real.exp (t*C k ω)) μ :=
    integrable_exp_mul_of_mem_Icc (t := t) (hi k).aemeasurable ((hbound k).mono fun ω h => abs_le.mp h)
  have hC0 : C 0 =ᵐ[μ] fun _ => 0 := by
    unfold C
    rw [hm0,condExp_bot]
    simp [A]
  have hCN : C N = (fun ω => F ω-A) := by
    unfold C
    rw [condExp_of_stronglyMeasurable (hle N) hmN hF]
  have hmom (t : ℝ) (k : ℕ) (hk : k≤N) :
      (∫ ω, Real.exp (t*C k ω) ∂μ)≤Real.exp ((k:ℝ)*(L*t)^2/2) := by
    induction k with
    | zero =>
      have he : ∫ ω, Real.exp (t*C 0 ω) ∂μ = 1 := by
        calc
          _ = ∫ _ : Ω, (1:ℝ) ∂μ := integral_congr_ae (by
            filter_upwards [hC0] with ω hω
            rw [hω,mul_zero,Real.exp_zero])
          _ = 1 := by simp
      rw [he]; norm_num
    | succ k ih =>
      have hk' : k<N := by omega
      let X := fun ω => (μ[F | m (k+1)]) ω-(μ[F | m k]) ω
      have hX : Integrable X μ := integrable_condExp.sub integrable_condExp
      have hcenter : μ[X | m k] =ᵐ[μ] fun _ => 0 := by
        have h := condExp_sub (μ := μ) (f := μ[F | m (k+1)]) (g := μ[F | m k])
          integrable_condExp integrable_condExp (m k)
        have htower := condExp_condExp_of_le (hmono (Nat.le_succ k)) (hle (k+1)) (μ := μ) (f := F)
        have hid := condExp_of_stronglyMeasurable (hle k) (f := μ[F | m k]) stronglyMeasurable_condExp integrable_condExp
        filter_upwards [h,htower] with ω h ht
        change (μ[X | m k]) ω=0
        rw [show X=(μ[F | m (k+1)])-(μ[F | m k]) by rfl,h]
        change (μ[μ[F | m (k+1)] | m k]) ω-(μ[μ[F | m k] | m k]) ω=0
        rw [ht,hid,sub_self]
      have hchord := conditional_chord (hle k) X hX hL (hjump k hk') hcenter t
      let U := fun ω => Real.exp (t*C k ω)
      let V := fun ω => Real.exp (t*X ω)
      have hu : StronglyMeasurable[m k] U := Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul (hmeas k))
      have hv : Integrable V μ := integrable_exp_mul_of_mem_Icc (t := t) hX.aemeasurable
        ((hjump k hk').mono fun ω h => abs_le.mp h)
      have huv : (U*V) = fun ω => Real.exp (t*C (k+1) ω) := by
        funext ω
        change Real.exp (t*C k ω)*Real.exp (t*X ω)=_
        rw [← Real.exp_add]
        congr 1
        dsimp [C,X]; ring
      have huvint : Integrable (U*V) μ := huv.symm ▸ hExp (k+1) t
      have hpull := condExp_mul_of_stronglyMeasurable_left hu huvint hv
      have hpullint : Integrable (U*μ[V | m k]) μ := integrable_condExp.congr hpull
      have hmul : ∀ᵐ ω ∂μ, U ω*(μ[V | m k]) ω≤U ω*Real.exp ((L*t)^2/2) := by
        filter_upwards [hchord] with ω hω
        exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      calc
        _ = ∫ ω, U ω*V ω ∂μ := by rw [← huv]; rfl
        _ = ∫ ω, (μ[U*V | m k]) ω ∂μ := (integral_condExp (hle k)).symm
        _ = ∫ ω, U ω*(μ[V | m k]) ω ∂μ := integral_congr_ae hpull
        _ ≤ ∫ ω, U ω*Real.exp ((L*t)^2/2) ∂μ := integral_mono_ae hpullint
          ((hExp k t).mul_const _) hmul
        _ = (∫ ω, U ω ∂μ)*Real.exp ((L*t)^2/2) := integral_mul_const _ _
        _ ≤ Real.exp ((k:ℝ)*(L*t)^2/2)*Real.exp ((L*t)^2/2) :=
          mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring
  refine ⟨?_,fun t => ?_⟩
  · intro t
    have h := hExp N t
    rw [hCN] at h
    exact h
  · have h := hmom t N le_rfl
    rw [hCN] at h
    change (∫ ω, Real.exp (t*(F ω-A)) ∂μ)≤Real.exp (((N:ℝ)*L^2)*t^2/2)
    convert h using 1
    congr 1
    ring

end
end FiniteRange.Games
