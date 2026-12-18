import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! O1: conditioning a bounded measurable function of a past and an
independent future. Revealing extra present information independent of
the future leaves the conditional mean of a deleted-band evaluation
unchanged. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω A B C : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
variable [MeasurableSpace C] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fubini identifies the conditional mean exactly by integrating out the
independent future; no regular conditional distribution is needed. -/
theorem condExp_independent_pair (X : Ω → A) (Y : Ω → B)
    (hX : Measurable X) (hY : Measurable Y) (hind : IndepFun X Y μ)
    (f : A×B → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0≤M) (hb : ∀ x, |f x|≤M) :
    μ[fun ω => f (X ω,Y ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      fun ω => ∫ y, f (X ω,y) ∂(μ.map Y) := by
  let G : A → ℝ := fun x => ∫ y, f (x,y) ∂(μ.map Y)
  have hν : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hξ : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  have hG : StronglyMeasurable G := hf.stronglyMeasurable.integral_prod_right'
  have hGm : StronglyMeasurable[MeasurableSpace.comap X ‹MeasurableSpace A›] (G ∘ X) := hG.comp_measurable (comap_measurable X)
  have hGbound (x : A) : |G x|≤M := by
    simpa [G,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const
      (μ := μ.map Y) (f := fun y => f (x,y)) (Filter.Eventually.of_forall fun y => by
        simpa [Real.norm_eq_abs] using hb (x,y))
  have hGint : Integrable (G ∘ X) μ := Integrable.of_mem_Icc (-M) M
    (hG.measurable.comp hX).aemeasurable (Filter.Eventually.of_forall fun ω => abs_le.mp (hGbound (X ω)))
  have hfi : Integrable (fun ω => f (X ω,Y ω)) μ := Integrable.of_mem_Icc (-M) M
    (hf.comp (hX.prodMk hY)).aemeasurable (Filter.Eventually.of_forall fun ω => abs_le.mp (hb _))
  symm
  change (G ∘ X) =ᵐ[μ] _
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hfi
    (fun s _ _ => hGint.integrableOn) (fun s hs _ => ?_) hGm.aestronglyMeasurable
  obtain ⟨T,hT,rfl⟩ := hs
  let F : A×B → ℝ := (Prod.fst ⁻¹' T).indicator f
  have hF : Measurable F := hf.indicator (measurable_fst hT)
  have hFb (x : A×B) : |F x|≤M := by
    by_cases hx : x∈Prod.fst ⁻¹' T
    · simpa [F,Set.indicator_of_mem hx] using hb x
    · simpa [F,Set.indicator_of_notMem hx] using hM
  have hFint : Integrable F ((μ.map X).prod (μ.map Y)) :=
    Integrable.of_mem_Icc (-M) M hF.aemeasurable (Filter.Eventually.of_forall fun x => abs_le.mp (hFb x))
  rw [← integral_indicator (hX hT),← integral_indicator (hX hT)]
  have h1 : ((X ⁻¹' T).indicator (fun ω => f (X ω,Y ω))) = F ∘ fun ω => (X ω,Y ω) := by
    funext ω
    by_cases h : X ω∈T <;> simp [F,h]
  have h2 : (X ⁻¹' T).indicator (G ∘ X) = (T.indicator G) ∘ X := by
    funext ω
    by_cases h : X ω∈T <;> simp [h]
  rw [h1,h2]
  simp only [Function.comp_apply]
  rw [← integral_map (hX.prodMk hY).aemeasurable hF.aestronglyMeasurable,
    hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,← integral_map hX.aemeasurable
      (hG.measurable.indicator hT).aestronglyMeasurable,integral_prod F hFint]
  symm
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x∈T
  · simp [F,G,hx]
  · simp [F,hx]

/-- The deleted-band conditional expectation is identical before and after
revealing a further part of the past when the whole revealed vector is
independent of the future vector. -/
theorem deleted_condExp_equal (X : Ω → A) (Y : Ω → B) (Z : Ω → C)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun (fun ω => (X ω,Y ω)) Z μ)
    (f : A×C → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0≤M) (hb : ∀ x, |f x|≤M) :
    μ[fun ω => f (X ω,Z ω) | MeasurableSpace.comap X inferInstance] =ᵐ[μ]
      μ[fun ω => f (X ω,Z ω) | MeasurableSpace.comap (fun ω => (X ω,Y ω)) inferInstance] := by
  have hind' : IndepFun X Z μ := hind.comp measurable_fst measurable_id
  have h₁ := condExp_independent_pair X Z hX hZ hind' f hf hM hb
  have h₂ := condExp_independent_pair (fun ω => (X ω,Y ω)) Z (hX.prodMk hY) hZ hind
    (fun p => f (p.1.1,p.2)) (hf.comp (measurable_fst.fst.prodMk measurable_snd)) hM
    (fun p => hb (p.1.1,p.2))
  exact h₁.trans h₂.symm

/-- Deleting a band with a uniformly bounded value effect and an unchanged
conditional mean bounds the actual Doob martingale increment. -/
theorem layer_increment_bound {m₁ m₂ : MeasurableSpace Ω}
    (F G : Ω → ℝ) (hF : Integrable F μ) (hG : Integrable G μ) {M : ℝ}
    (hb : ∀ᵐ ω ∂μ, |F ω-G ω|≤M)
    (hcancel : μ[G | m₂] =ᵐ[μ] μ[G | m₁]) :
    ∀ᵐ ω ∂μ, |(μ[F | m₂]) ω-(μ[F | m₁]) ω|≤2*M := by
  have h₁ := ae_bdd_abs_condExp_of_ae_bdd_abs (m := m₁) hb
  have h₂ := ae_bdd_abs_condExp_of_ae_bdd_abs (m := m₂) hb
  filter_upwards [h₁,h₂,condExp_sub hF hG m₁,condExp_sub hF hG m₂,hcancel] with ω h₁ h₂ he₁ he₂ hc
  change |(μ[F-G | m₁]) ω|≤M at h₁
  change |(μ[F-G | m₂]) ω|≤M at h₂
  rw [he₁] at h₁
  rw [he₂] at h₂
  change |(μ[F | m₁]) ω-(μ[G | m₁]) ω|≤M at h₁
  change |(μ[F | m₂]) ω-(μ[G | m₂]) ω|≤M at h₂
  rw [← hc] at h₁
  rw [show (μ[F | m₂]) ω-(μ[F | m₁]) ω =
    ((μ[F | m₂]) ω-(μ[G | m₂]) ω)-((μ[F | m₁]) ω-(μ[G | m₂]) ω) by ring]
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

end
end FiniteRange.Games
