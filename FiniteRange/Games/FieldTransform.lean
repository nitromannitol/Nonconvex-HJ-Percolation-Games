import FiniteRange.Games.LayerLocality

/-! Field-wise deterministic measurable transformations preserve joint
stationarity and do not increase the finite dependence range. This
includes adding the deterministic tilt and a constant charge, and
restricting or transposing the action indices. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J K L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable [Fintype K] [Nonempty K] [Fintype L] [Nonempty L]

def transformField (f : SiteVector I J → SiteVector K L) (g : Ω → PayoffField X I J) :
    Ω → PayoffField X K L := fun ω x => f (g ω x)

theorem transformField_measurable (f : SiteVector I J → SiteVector K L) (hf : Measurable f)
    (g : Ω → PayoffField X I J) (hg : Measurable g) : Measurable (transformField f g) :=
  measurable_pi_iff.mpr fun x => hf.comp ((measurable_pi_apply x).comp hg)

theorem transformField_stationary [Add X] (f : SiteVector I J → SiteVector K L) (hf : Measurable f)
    (g : Ω → PayoffField X I J) (hg : Measurable g) (hs : Stationary μ g) :
    Stationary μ (transformField f g) := by
  intro z
  let F := fun G : PayoffField X I J => transformField f id G
  have hF : Measurable F := transformField_measurable f hf id measurable_id
  have hg' : Measurable (fun ω x => g ω (x+z)) :=
    measurable_pi_iff.mpr fun x => (measurable_pi_apply (x+z)).comp hg
  change μ.map (F ∘ fun ω x => g ω (x+z))=μ.map (F ∘ g)
  rw [← Measure.map_map hF hg',← Measure.map_map hF hg,hs z]

theorem transformField_restriction_le (f : SiteVector I J → SiteVector K L) (hf : Measurable f)
    (g : Ω → PayoffField X I J) (S : Set X) :
    restrictionSigma (transformField f g) S≤restrictionSigma g S := by
  apply iSup_le
  intro x
  change MeasurableSpace.comap (f ∘ fun ω => g ω x) inferInstance≤_
  rw [← MeasurableSpace.comap_comp]
  exact (MeasurableSpace.comap_mono hf.comap_le).trans
    (le_iSup (fun y : S => MeasurableSpace.comap (fun ω => g ω y) inferInstance) x)

theorem transformField_finiteRange (f : SiteVector I J → SiteVector K L) (hf : Measurable f)
    (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    (hd : FiniteRangeDependence distFn μ g) :
    FiniteRangeDependence distFn μ (transformField f g) := by
  obtain ⟨ρ,hρ,hdep⟩ := hd
  exact ⟨ρ,hρ,fun S T hsep => indep_of_indep_of_le (hdep S T hsep)
    (transformField_restriction_le f hf g S) (transformField_restriction_le f hf g T)⟩

end
end FiniteRange.Games
