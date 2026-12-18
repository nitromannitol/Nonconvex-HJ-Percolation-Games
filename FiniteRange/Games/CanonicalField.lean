import FiniteRange.Games.FieldErgodic
import FiniteRange.Games.LayerLocality
import FiniteRange.Games.SegmentMean

/-! Canonical field laws inherit stationarity and finite-range dependence
from any given measurable realization. The singleton second action array
is measurably equivalent to the scalar-action field used in O2. -/

open MeasureTheory ProbabilityTheory Set

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem canonical_field_shift_preserving (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g) (z : Site d) :
    MeasurePreserving (translateSiteField z) (μ.map g) (μ.map g) := by
  refine ⟨translateSiteField_measurable z,?_⟩
  rw [Measure.map_map (translateSiteField_measurable z) hg]
  exact hs z

theorem canonical_field_finiteRange (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g)
    (hdep : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g) :
    FiniteRangeDependence (fun x y => dist (embed x) (embed y)) (μ.map g) id := by
  obtain ⟨ρ,hρ,h⟩ := hdep
  refine ⟨ρ,hρ,?_⟩
  intro S T hsep
  apply (Indep_iff _ _ _).mpr
  intro E F hE hF
  have heS : MeasurableSpace.comap g (restrictionSigma (I := I) (J := J) id S)=restrictionSigma g S := by
    simp only [restrictionSigma,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def,id_eq]
  have heT : MeasurableSpace.comap g (restrictionSigma (I := I) (J := J) id T)=restrictionSigma g T := by
    simp only [restrictionSigma,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def,id_eq]
  have hE' : MeasurableSet[restrictionSigma g S] (g ⁻¹' E) := by
    rw [← heS]
    exact hE.preimage (measurable_iff_comap_le.mpr le_rfl)
  have hF' : MeasurableSet[restrictionSigma g T] (g ⁻¹' F) := by
    rw [← heT]
    exact hF.preimage (measurable_iff_comap_le.mpr le_rfl)
  have hEm : MeasurableSet E := (restrictionSigma_le (I := I) (J := J) id measurable_id S) E hE
  have hFm : MeasurableSet F := (restrictionSigma_le (I := I) (J := J) id measurable_id T) F hF
  rw [Measure.map_apply hg (hEm.inter hFm),Measure.map_apply hg hEm,Measure.map_apply hg hFm,
    Set.preimage_inter]
  exact (Indep_iff _ _ _).mp (h S T hsep) _ _ hE' hF'

theorem canonical_field_shift_ergodic (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g)
    (hdep : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ g)
    (z : Site d) (hz : z≠0) :
    Ergodic (translateSiteField z) (μ.map g) := by
  letI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  exact finiteRange_shift_ergodic z hz
    (canonical_field_shift_preserving g hg hs z) (canonical_field_finiteRange g hg hdep)

def scalarMatrixEquiv : (Site d → I → ℝ) ≃ᵐ PayoffField (Site d) I Unit where
  toFun f x i _ := f x i
  invFun f x i := f x i ()
  left_inv f := rfl
  right_inv f := by funext x i j; cases j; rfl
  measurable_toFun := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun _ => (measurable_pi_apply i).comp (measurable_pi_apply x)
  measurable_invFun := measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply ()).comp ((measurable_pi_apply i).comp (measurable_pi_apply x))

theorem canonical_scalar_shift_preserving (g : Ω → Site d → I → ℝ)
    (hg : Measurable g) (hs : Stationary μ (fun ω x i (_ : Unit) => g ω x i)) (z : Site d) :
    MeasurePreserving (shiftField z) (μ.map g) (μ.map g) := by
  let e := scalarMatrixEquiv (d := d) (I := I)
  have hpres : MeasurePreserving e.symm (μ.map (e ∘ g)) (μ.map g) := by
    refine ⟨e.symm.measurable,?_⟩
    rw [Measure.map_map e.symm.measurable (e.measurable.comp hg)]
    simp [Function.comp_def]
  have h := canonical_field_shift_preserving (e ∘ g) (e.measurable.comp hg) hs z
  exact hpres.of_semiconj h (fun f => rfl) (shiftFieldEquiv z).measurable

theorem canonical_scalar_shift_ergodic (g : Ω → Site d → I → ℝ)
    (hg : Measurable g) (hs : Stationary μ (fun ω x i (_ : Unit) => g ω x i))
    (hdep : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ
      (fun ω x i (_ : Unit) => g ω x i)) (z : Site d) (hz : z≠0) :
    Ergodic (shiftField z) (μ.map g) := by
  let e := scalarMatrixEquiv (d := d) (I := I)
  have hpres : MeasurePreserving e.symm (μ.map (e ∘ g)) (μ.map g) := by
    refine ⟨e.symm.measurable,?_⟩
    rw [Measure.map_map e.symm.measurable (e.measurable.comp hg)]
    simp [Function.comp_def]
  exact hpres.ergodic_of_ergodic_semiconj
    (canonical_field_shift_ergodic (e ∘ g) (e.measurable.comp hg) hs hdep z hz)
    (shiftFieldEquiv z).measurable (fun f => rfl)

end
end FiniteRange.Games
