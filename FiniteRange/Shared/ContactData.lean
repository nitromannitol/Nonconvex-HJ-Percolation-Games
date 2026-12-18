import FiniteRange.Shared.BoundaryBody

/-! The uniform estimates and local laws used in the threshold proofs.
Constants are selected before the level within a bounded interval. -/
open Set Metric Filter MeasureTheory ProbabilityTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

structure ContactData (μ : Measure Ω) (S : Ω → Evolution d) (H : Ω → Hamiltonian d)
    (p : Space d) (a C M : ℝ) : Prop where
  bounds : ∀ c ∈ Ioo (a-1) a, PlaneBounds S p c C M
  localPlane : PlaneLocal S H (witnessCap p C) M
  localContact : ∀ R > 0, ∀ v > 0, ∀ c q x, MeasurableSet[restrictionSigma H (closedBall x (2*R))]
    (contactEvent (fun ω => affineDecrease (S ω)) M (witnessCap p C) R v c q x)
  statContact : ∀ R > 0, ∀ v > 0, ∀ c q, ‖q‖ ≤ witnessCap p C → ∀ x,
    μ.real (contactEvent (fun ω => affineDecrease (S ω)) M (witnessCap p C) R v c q x) =
    μ.real (contactEvent (fun ω => affineDecrease (S ω)) M (witnessCap p C) R v c q 0)
  statSlope : ∀ s > 0, ∀ c q x, ‖q‖ ≤ witnessCap p C →
    μ.real (slopeEvent (fun ω => affineDecrease (S ω)) (M*s) c s q x) =
    μ.real (slopeEvent (fun ω => affineDecrease (S ω)) (M*s) c s q 0)

theorem boundary_step (hd : 2 ≤ d) (h : AffineLaw μ (affineField S))
    (hdep : FiniteRangeDependence μ H)
    (hb : ∀ p a, ∃ C M, ContactData μ S H p a C M)
    (ht : ∀ n, ∀ hn : n ≠ 0, TangentConvergence μ (reversedField (affineField S)) hn) :
    BoundaryStep μ (affineField S) := by
  obtain ⟨ρ,_,hρ⟩ := hdep
  intro n prev p a b hab ha hp hhigh
  obtain ⟨c,hbc,hc⟩ := exists_between hhigh
  obtain ⟨η,hη,hη'⟩ := exists_between (sub_pos.mpr hc)
  obtain ⟨C,M,hdata⟩ := hb p (c+1/2)
  obtain ⟨K,hK,_,hi,hf⟩ := boundary_body hd h (Nat.succ_ne_zero n) (ht _ _) prev ha hp hab
    hbc hη (by linarith) (hdata.bounds c ⟨by linarith,by linarith⟩) hρ hdata.localPlane
  exact ⟨K,hK,hi,fun x hx => ⟨(hf x hx).1.le,(hf x hx).2⟩⟩

end FiniteRange.HJ
