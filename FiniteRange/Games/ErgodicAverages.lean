import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! X6: the permitted pointwise ergodic theorem, and elementary
applications to the conditional limiting densities of decreasing marks.
The external contract is the ordinary probability-preserving ergodic
theorem, including its nonergodic conditional-expectation conclusion. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def ergodicAverage (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range n, f (T^[j] ω))/n

def X6Pointwise (μ : Measure Ω) : Prop :=
  ∀ (T : Ω → Ω), MeasurePreserving T μ μ → ∀ f : Ω → ℝ, Integrable f μ →
    ∀ᵐ ω ∂μ, Tendsto (fun n => ergodicAverage T f n ω) atTop
      (𝓝 ((μ[f | MeasurableSpace.invariants T]) ω))

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An ergodic shift has constant conditional mean on invariant events. -/
theorem ergodic_condExp_mean (T : Ω → Ω) (hT : Ergodic T μ) (f : Ω → ℝ) :
    μ[f | MeasurableSpace.invariants T] =ᵐ[μ] fun _ => ∫ ω, f ω ∂μ := by
  let g := μ[f | MeasurableSpace.invariants T]
  have hg : Measurable[MeasurableSpace.invariants T] g := stronglyMeasurable_condExp.measurable
  obtain ⟨c,hc⟩ := hT.toPreErgodic.ae_eq_const_of_ae_eq_comp
    (hg.mono (MeasurableSpace.invariants_le T) le_rfl)
    (MeasurableSpace.comp_eq_of_measurable_invariants hg)
  have he : (∫ ω, f ω ∂μ)=c := by
    rw [← integral_condExp (MeasurableSpace.invariants_le T), show (μ[f | MeasurableSpace.invariants T])=g from rfl,
      integral_congr_ae hc]
    simp
  simpa [he,g,Function.const_def] using hc

theorem ergodic_average_ae (hX6 : X6Pointwise μ) (T : Ω → Ω) (hT : Ergodic T μ)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ergodicAverage T f n ω) atTop (𝓝 (∫ ω',f ω' ∂μ)) := by
  filter_upwards [hX6 T hT.toMeasurePreserving f hf,ergodic_condExp_mean T hT f] with ω hlim he
  rwa [he] at hlim

theorem invariants_inverse (T : Ω ≃ Ω) : MeasurableSpace.invariants T.symm=MeasurableSpace.invariants T := by
  ext s
  rw [MeasurableSpace.measurableSet_invariants,MeasurableSpace.measurableSet_invariants]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    rw [← h,← Set.preimage_comp]
    simpa using h.symm
  · intro h
    rw [← h,← Set.preimage_comp]
    simpa using h.symm

/-- Conditional expectations of decreasing, nonnegative integrable
marks with a pointwise zero limit have a common almost-sure zero limit.
The argument uses monotonicity and dominated convergence, not an
extra ergodic or decorrelation assumption. -/
theorem conditional_marks_vanish (m : MeasurableSpace Ω) (hm : m≤mΩ)
    (f : ℕ → Ω → ℝ) (W : Ω → ℝ) (hW : Integrable W μ)
    (hf : ∀ n, Integrable (f n) μ)
    (hnon : ∀ᵐ ω ∂μ, ∀ n, 0≤f n ω)
    (hbound : ∀ᵐ ω ∂μ, ∀ n, f n ω≤W ω)
    (hanti : ∀ᵐ ω ∂μ, Antitone (fun n => f n ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (μ[f n | m]) ω) atTop (𝓝 0) := by
  letI : MeasurableSpace Ω := mΩ
  let g := fun n => μ[f n | m]
  have hgi (n : ℕ) : Integrable (g n) μ := integrable_condExp
  have hga (n : ℕ) : ∀ᵐ ω ∂μ, 0≤g n ω := condExp_nonneg (hnon.mono fun ω h => h n)
  have hgb (n : ℕ) : ∀ᵐ ω ∂μ, g n ω≤(μ[W | m]) ω :=
    condExp_mono (hf n) hW (hbound.mono fun ω h => h n)
  have hgm (n k : ℕ) : ∀ᵐ ω ∂μ, n≤k → g k ω≤g n ω := by
    by_cases h : n≤k
    · exact (condExp_mono (hf k) (hf n) (hanti.mono fun ω ha => ha h)).mono (fun _ hh _ => hh)
    · exact Eventually.of_forall fun _ hh => False.elim (h hh)
  have hgall := ae_all_iff.mpr hga
  have hgball := ae_all_iff.mpr hgb
  have hgmon := ae_all_iff.mpr (fun n => ae_all_iff.mpr (hgm n))
  let L := fun ω => ⨅ n, g n ω
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => g n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hgall,hgmon] with ω h₁ h₂
    exact tendsto_atTop_ciInf (fun n k h => h₂ n k h) ⟨0,fun y hy => by obtain ⟨n,rfl⟩ := hy; exact h₁ n⟩
  have hDom : ∀ n, ∀ᵐ ω ∂μ, ‖g n ω‖≤(μ[W | m]) ω := by
    intro n
    filter_upwards [hga n,hgb n] with ω h₁ h₂
    rwa [Real.norm_of_nonneg h₁]
  have hLt : Tendsto (fun n => ∫ ω, g n ω ∂μ) atTop (𝓝 (∫ ω, L ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun n => (hgi n).aestronglyMeasurable)
      integrable_condExp hDom ht
  have hFt : Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence W (fun n => (hf n).aestronglyMeasurable) hW
      (fun n => by filter_upwards [hnon,hbound] with ω hn hb; rw [Real.norm_of_nonneg (hn n)]; exact hb n) hlim
    simpa using h
  have he (n : ℕ) : (∫ ω, g n ω ∂μ)=∫ ω, f n ω ∂μ := integral_condExp hm
  simp_rw [he] at hLt
  have hLzero : (∫ ω, L ω ∂μ)=0 := tendsto_nhds_unique hLt hFt
  have hLa : AEMeasurable L μ := aemeasurable_of_tendsto_metrizable_ae' (f := g)
    (fun n => (hgi n).aemeasurable) ht
  have hLb : ∀ᵐ ω ∂μ, 0≤L ω∧L ω≤(μ[W | m]) ω := by
    filter_upwards [ht,hgall,hgball] with ω ht ha hb
    exact ⟨ge_of_tendsto ht (Eventually.of_forall ha),le_of_tendsto ht (Eventually.of_forall hb)⟩
  have hLi : Integrable L μ := (integrable_condExp (f := W) (m := m)).mono' hLa.aestronglyMeasurable
    (hLb.mono fun ω h => by rw [Real.norm_of_nonneg h.1]; exact h.2)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (hLb.mono fun _ h => h.1) hLi).mp hLzero
  filter_upwards [ht,hae] with ω h₁ h₂
  rwa [h₂] at h₁

end
end FiniteRange.Games
