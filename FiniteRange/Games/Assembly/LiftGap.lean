import FiniteRange.Games.SpatialTests
import FiniteRange.Shared.PlaneTests

/-! C7. Separated transverse supports remain disjoint after lifting, even
when the two starts do not belong to the same coordinate plane. -/
open MeasureTheory Set
namespace FiniteRange.Games.Counterexample
variable {d : ℕ}

theorem transverse_disjoint {S T : Finset (PlaneSite × Bool)} (h : Disjoint S T)
    (u v : Fin d → ℤ) : Disjoint (liftedSupport d u S) (liftedSupport d v T) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨b,hb',he⟩ := Finset.mem_image.mp ha
  obtain ⟨c,hc',he'⟩ := Finset.mem_image.mp hb
  have heq := congrArg (fun z : Site (d+2) × Bool => (planePart z.1,z.2)) (he.trans he'.symm)
  have hbc : b = c := by simpa only [planePart_joinPlane,Prod.mk.eta] using heq
  exact Finset.disjoint_left.mp h hb' (hbc.symm ▸ hc')

theorem shifted_plane_law (p : unitInterval) (x : Site (d+2))
    {E : Set (BondField PlaneSite)} (hE : MeasurableSet E) :
    (bondLaw (Site (d+2)) p).real (planeRestriction d (extraPart x) ⁻¹'
      (shiftBond (planePart x) ⁻¹' E)) = (bondLaw PlaneSite p).real E := by
  have hm : Measurable (planeRestriction d (extraPart x)) :=
    measurable_pi_lambda _ fun z => measurable_pi_apply (joinPlane d z (extraPart x))
  rw [← shiftedTest_probability p (planePart x) hE,measureReal_def,
    ← Measure.map_apply hm (shiftBond_measurable _ hE),planeRestriction_law]
  rfl

theorem lifted_gap (p : unitInterval) {a W m : ℤ} (ha : 1 < a) (hW : 0 ≤ W)
    (hm : 0 < m) (x y : Site (d+2))
    (hsep : 2*(a+W) < |transverse (planePart x)-transverse (planePart y)|) :
    (bondLaw PlaneSite p).real {ω | LongTest ω a W m 12} *
      (bondLaw PlaneSite p).real {ω | ShortTest ω a W m 12} ≤
      (bondLaw (Site (d+2)) p).real {ω | ∀ rule,
        1/4 ≤ (game (planeJump d) ω).average rule (12*m).toNat x -
          (game (planeJump d) ω).average rule (12*m).toNat y} := by
  let E := planeRestriction d (extraPart x) ⁻¹'
    (shiftBond (planePart x) ⁻¹' {ω | LongTest ω a W m 12})
  let F := planeRestriction d (extraPart y) ⁻¹'
    (shiftBond (planePart y) ⁻¹' {ω | ShortTest ω a W m 12})
  have hE := liftedSupport_readsOnly d (extraPart x)
    (shiftedTest_readsOnly (planePart x) _ (LongTest_readsOnly a W m 12))
  have hF := liftedSupport_readsOnly d (extraPart y)
    (shiftedTest_readsOnly (planePart y) _ (ShortTest_readsOnly a W m 12))
  have hd := shiftedSupport_disjoint (S := longSupport a W m 12) (T := shortSupport a W m 12)
    (fun _ hb => longSupport_transverse (by omega : 0 ≤ a) hW hb)
    (fun _ hb => shortSupport_transverse (by omega : 0 ≤ a) hW hb) _ _ hsep
  have hi := (ReadsOnly.independent p hE hF (transverse_disjoint hd _ _)).measure_inter_eq_mul
  let μ := bondLaw (Site (d+2)) p
  have heq : μ.real (E ∩ F) = μ.real E * μ.real F := by
    simp only [E,F,μ,measureReal_def,hi,ENNReal.toReal_mul]
  rw [← shifted_plane_law p x (LongTest_measurable a W m 12),
    ← shifted_plane_law p y (ShortTest_measurable a W m 12),← heq]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω rule
  change 1/4 ≤ evaluate (game (planeJump d) ω) rule (12*m).toNat x false -
    evaluate (game (planeJump d) ω) rule (12*m).toNat y false
  rw [plane_eval,plane_eval,evaluate,evaluate]
  have h₁ := longTest_at_center (planeRestriction d (extraPart x) ω) (planePart x)
    ha hm hω.1 rule
  have h₂ := shortTest_at_center (planeRestriction d (extraPart y) ω) (planePart y)
    ha hW hm hω.2 rule
  linarith

end FiniteRange.Games.Counterexample
