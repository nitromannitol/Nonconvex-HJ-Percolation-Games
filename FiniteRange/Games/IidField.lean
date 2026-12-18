import FiniteRange.Games.RandomField

/-! G3: an i.i.d. canonical site-vector field is stationary and has zero
range, allowing arbitrary dependence among the entries at a site. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J : Type*} [MeasurableSpace Ω] [AddCommGroup X]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem iidSite_stationary (g : Ω → PayoffField X I J) (hg : Measurable g)
    (hiid : IidSiteVectors μ g) : Stationary μ g := by
  intro z
  have ht : iIndepFun (fun x ω => g ω (x+z)) μ := hiid.1.precomp (fun _ _ h => add_right_cancel h)
  have hm (x : X) : Measurable (fun ω => g ω x) := (measurable_pi_apply x).comp hg
  have he₁ := ht.map_fun_eq_infinitePi_map (fun x => hm (x+z))
  have he₂ := hiid.1.map_fun_eq_infinitePi_map hm
  rw [he₁,he₂]
  congr 1
  funext x
  exact (hiid.2 (x+z) x).map_eq

theorem iidSite_indep_restrictions (g : Ω → PayoffField X I J) (hg : Measurable g)
    (hiid : IidSiteVectors μ g) (S T : Set X) (hST : Disjoint S T) :
    Indep (restrictionSigma g S) (restrictionSigma g T) μ := by
  have hi := (iIndepFun_iff_iIndep _ _ _).mp hiid.1
  have h := indep_iSup_of_disjoint (m := fun x : X => MeasurableSpace.comap (fun ω => g ω x) inferInstance)
    (fun x => ((measurable_pi_apply x).comp hg).comap_le) hi hST
  simpa only [restrictionSigma,iSup_subtype] using h

theorem iidSite_finiteRange (g : Ω → PayoffField X I J) (hg : Measurable g)
    (hiid : IidSiteVectors μ g) (distFn : X → X → ℝ) (hself : ∀ x, distFn x x=0) :
    FiniteRangeDependence distFn μ g := by
  refine ⟨0,le_rfl,fun S T hs => iidSite_indep_restrictions g hg hiid S T ?_⟩
  obtain ⟨r,hr,hsep⟩ := hs
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h := hsep x hx x hy
  rw [hself] at h
  linarith

end
end FiniteRange.Games
