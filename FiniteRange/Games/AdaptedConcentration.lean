import FiniteRange.Games.LayerConcentration

/-! L7: a bounded adapted sequence of conditionally centered increments
has the same conditional chord estimate as a layer martingale. The
bound can be chosen separately for each finite prefix. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem adapted_sum_subGaussian (X : ℕ → Ω → ℝ) (m : ℕ → MeasurableSpace Ω)
    (hle : ∀ k, m k≤mΩ) (hmono : Monotone m)
    (hXi : ∀ k, Integrable (X k) μ) (hXm : ∀ k, StronglyMeasurable[m (k+1)] (X k))
    (hcenter : ∀ k, μ[X k | m k] =ᵐ[μ] fun _ => 0)
    (N : ℕ) {L : ℝ} (hL : 0<L) (hb : ∀ k<N, ∀ᵐ ω ∂μ, |X k ω|≤L) :
    HasSubgaussianMGF (fun ω => ∑ k∈Finset.range N, X k ω) ⟨(N:ℝ)*L^2,by positivity⟩ μ := by
  let C := fun k ω => ∑ i∈Finset.range k, X i ω
  have hC0 (ω : Ω) : C 0 ω=0 := by simp [C]
  have hCs (k : ℕ) (ω : Ω) : C (k+1) ω=C k ω+X k ω := by simp [C,Finset.sum_range_succ]
  have hi (k : ℕ) : Integrable (C k) μ := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      rw [show C (k+1)=C k+X k by funext ω; exact hCs k ω]
      exact ih.add (hXi k)
  have hmeas (k : ℕ) : StronglyMeasurable[m k] (C k) := by
    induction k with
    | zero => simpa [C] using (stronglyMeasurable_const : StronglyMeasurable[m 0] (fun _ : Ω => (0:ℝ)))
    | succ k ih =>
      have h := (ih.mono (hmono (Nat.le_succ k))).add (hXm k)
      rw [show C (k+1)=C k+X k by funext ω; exact hCs k ω]
      exact h
  have hbound (k : ℕ) (hk : k≤N) : ∀ᵐ ω ∂μ, |C k ω|≤k*L := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      filter_upwards [ih (Nat.le_of_succ_le hk),hb k (by omega)] with ω hω hx
      rw [hCs]
      exact (abs_add_le _ _).trans (by push_cast; linarith only [hω,hx])
  have hExp (k : ℕ) (hk : k≤N) (t : ℝ) : Integrable (fun ω => Real.exp (t*C k ω)) μ :=
    integrable_exp_mul_of_mem_Icc (t := t) (hi k).aemeasurable ((hbound k hk).mono fun ω h => abs_le.mp h)
  have hmom (t : ℝ) (k : ℕ) (hk : k≤N) :
      (∫ ω, Real.exp (t*C k ω) ∂μ)≤Real.exp ((k:ℝ)*(L*t)^2/2) := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      have hk' : k<N := by omega
      have hchord := conditional_chord (hle k) (X k) (hXi k) hL (hb k hk') (hcenter k) t
      let U := fun ω => Real.exp (t*C k ω)
      let V := fun ω => Real.exp (t*X k ω)
      have hu : StronglyMeasurable[m k] U := Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.mul (hmeas k))
      have hv : Integrable V μ := integrable_exp_mul_of_mem_Icc (t := t) (hXi k).aemeasurable
        ((hb k hk').mono fun ω h => abs_le.mp h)
      have huv : U*V=fun ω => Real.exp (t*C (k+1) ω) := by
        funext ω
        change Real.exp (t*C k ω)*Real.exp (t*X k ω)=_
        rw [← Real.exp_add,hCs]
        congr 1
        ring
      have huvint : Integrable (U*V) μ := huv.symm ▸ hExp (k+1) hk t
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
          ((hExp k (Nat.le_of_succ_le hk) t).mul_const _) hmul
        _ = (∫ ω, U ω ∂μ)*Real.exp ((L*t)^2/2) := integral_mul_const _ _
        _ ≤ Real.exp ((k:ℝ)*(L*t)^2/2)*Real.exp ((L*t)^2/2) :=
          mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hk)) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add,Nat.cast_succ]; congr 1; ring
  refine ⟨fun t => hExp N le_rfl t,fun t => ?_⟩
  have h := hmom t N le_rfl
  change (∫ ω, Real.exp (t*C N ω) ∂μ)≤Real.exp (((N:ℝ)*L^2)*t^2/2)
  convert h using 1
  congr 1
  ring

end
end FiniteRange.Games
