import FiniteRange.Games.ContactStationary
import FiniteRange.Games.CanonicalField

/-! L1/L8. Reindexing whole site vectors and applying a measurable
sitewise transformation preserves finite range at the stated scale.
The field law itself has the same dependence range. -/
open MeasureTheory ProbabilityTheory Set
namespace FiniteRange.Games
noncomputable section
variable {I J K L Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem FiniteRangeDependence.pullback {d : X→X→ℝ} {e : Y→Y→ℝ}
    {g : Ω→PayoffField X I J} (h : FiniteRangeDependence d μ g)
    (φ : Y → X) (hd : ∀ x y, e x y ≤ d (φ x) (φ y))
    (F : Y → SiteVector I J → SiteVector K L) (hF : ∀ x, Measurable (F x)) :
    FiniteRangeDependence e μ (fun ω y => F y (g ω (φ y))) := by
  obtain ⟨ρ,hρ,hi⟩ := h
  have hm (A : Set Y) :
      restrictionSigma (fun ω y => F y (g ω (φ y))) A ≤ restrictionSigma g (φ '' A) := by
    apply iSup_le
    intro x
    let z : φ '' A := ⟨φ x,mem_image_of_mem φ x.property⟩
    refine le_trans ?_ (le_iSup (fun y : φ '' A =>
      MeasurableSpace.comap (fun ω => g ω y) inferInstance) z)
    exact measurable_iff_comap_le.mp ((hF x).comp (measurable_iff_comap_le.mpr le_rfl))
  refine ⟨ρ,hρ,fun S T hst => ?_⟩
  obtain ⟨r,hr,hs⟩ := hst
  have hsep : SeparatedBy d ρ (φ '' S) (φ '' T) := by
    refine ⟨r,hr,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hs x hx y hy).trans (hd x y)
  exact indep_of_indep_of_le (hi _ _ hsep) (hm S) (hm T)

theorem FiniteRangeDependence.field_law {d : X→X→ℝ} {g : Ω→PayoffField X I J}
    (h : FiniteRangeDependence d μ g) (hg : Measurable g) :
    FiniteRangeDependence d (μ.map g) id := by
  obtain ⟨ρ,hρ,hi⟩ := h
  have hm (S : Set X) : @Measurable Ω (PayoffField X I J) (restrictionSigma g S)
      (restrictionSigma (I:=I) (J:=J) id S) g := by
    rw [measurable_iff_comap_le]
    simp only [restrictionSigma,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,
      Function.comp_def,id_eq,le_refl]
  refine ⟨ρ,hρ,fun S T hst => (Indep_iff _ _ _).mpr ?_⟩
  intro E F hE hF
  have hE' : MeasurableSet E := (restrictionSigma_le_ambient (I:=I) (J:=J) id measurable_id S) E hE
  have hF' : MeasurableSet F := (restrictionSigma_le_ambient (I:=I) (J:=J) id measurable_id T) F hF
  rw [Measure.map_apply hg (hE'.inter hF'),Measure.map_apply hg hE',Measure.map_apply hg hF',
    preimage_inter]
  exact (Indep_iff _ _ _).mp (hi S T hst) _ _ (hm S hE) (hm T hF)

end
end FiniteRange.Games
