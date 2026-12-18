import FiniteRange.Shared.ContactDecay

/-! D7 applied to the last implication of HJ G3. The deterministic bounds are
uniform in the environment. The same constants work for all c in (a-1,a). -/
namespace FiniteRange.HJ
open Filter MeasureTheory ProbabilityTheory Set Metric FiniteRange.Shared
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d l : ℕ} {M C c u ρ : ℝ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}
  {p q : Space d}

def witnessCap (p : Space d) (C : ℝ) := ‖p‖ + 4*C + 2

/-- Slice of the F1–F3 bounds used in the affine extremum construction. -/
structure PlaneBounds (S : Ω → Evolution d) (p : Space d) (c C M : ℝ) : Prop where
  speed : 1 ≤ M
  constant : 1 ≤ C
  semi : ∀ ω, IsEvolutionSemigroup (S ω)
  add : ∀ ω, AddsConstants (S ω)
  localOrder : ∀ ω, LocalOrder (S ω) (witnessCap p C) M
  moduli : ∃ L A : ℝ, 0 ≤ L ∧ 0 ≤ A ∧ ‖p‖ + L ≤ C ∧ A + |c| ≤ C ∧
    (∀ ω t, 0 ≤ t → SpatialLipschitz L (S ω t (plane p))) ∧
    ∀ ω x s t, 0 ≤ s → 0 ≤ t → |S ω s (plane p) x - S ω t (plane p) x| ≤ A * |s-t|

omit [MeasurableSpace Ω] in
theorem PlaneBounds.witness (h : PlaneBounds S p c C M) {ω : Ω} {t η : ℝ}
    (ht : 0 < t) (hη : 0 < η) (hbig : c+η < affineDecrease (S ω) t 0 p) :
    ∃ y ∈ ball 0 (M*t), ∃ w : Space d → ℝ,
      SpatialLipschitz (4*C) (fun x => w x - plane p x) ∧
      (∀ z, plane p z ≤ w (y+z) ∧ w (y+z) ≤ plane p z + 4*C*‖z‖) ∧
      (∀ z h, ‖z‖ < η*t/(4*C) → 0 < h → h < η*t/(4*C) →
        S ω h w (y+z) ≤ w (y+z) - c*h) := by
  obtain ⟨L,A,hL,hA,hCL,hCA,hsp,htm⟩ := h.moduli
  exact contact_witness p ht hη h.speed h.constant hL hA hCL hCA (hsp ω) (htm ω)
    (h.semi ω) (h.add ω) (h.localOrder ω) hbig

omit [MeasurableSpace Ω] in
theorem PlaneBounds.local_witness (h : PlaneBounds S p c C M)
    (hu : 0 < u) (hq : ‖q-p‖ ≤ u) (ω : Ω) (t η R : ℝ) (ht : 0 < t) (hη : 0 < η)
    (hR : 0 ≤ R) (hR' : R < η*t/(4*C)) (hbig : c+η < affineDecrease (S ω) t 0 p)
    (i : ℕ) :
    ∃ y, ‖y‖ ≤ M*t ∧ ContactAt (affineDecrease (S ω)) M (witnessCap p C) R
      (contactSlope u i) c q y := by
  obtain ⟨y,hy,w,hw,hp,hstep⟩ := h.witness ht hη hbig
  have hv : ‖q-p‖ ≤ contactSlope u i :=
    hq.trans (le_mul_of_one_le_right hu.le (le_add_of_nonneg_right (by positivity)))
  refine ⟨y,by simpa [mem_ball] using (mem_ball.mp hy).le,?_⟩
  exact local_contact_of_witness h.speed hR hR' (by unfold witnessCap; linarith)
    (by linarith [h.constant]) hv (h.add ω) (h.localOrder ω) hw hp hstep

theorem contact_threshold (hl : l ≠ 0) (h : AffineLaw μ (affineField S))
    (hdet : PlaneBounds S p c C M) (hu : 0 < u) (hq : ‖q-p‖ ≤ u)
    (hqP : ‖q‖ ≤ witnessCap p C) (hc : levelU μ hl (affineField S) q < c)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hlocal : ∀ s > 0, ∀ i a, MeasurableSet[restrictionSigma H (closedBall a (2*(M*s)))]
      (contactEvent (fun ω => affineDecrease (S ω)) M (witnessCap p C) (M*s)
        (contactSlope u i) c q a))
    (hstat : ∀ s > 0, ∀ i a,
      μ.real (contactEvent (fun ω => affineDecrease (S ω)) M (witnessCap p C) (M*s)
        (contactSlope u i) c q a) =
      μ.real (contactEvent (fun ω => affineDecrease (S ω)) M (witnessCap p C) (M*s)
        (contactSlope u i) c q 0))
    (hw : ∀ s > 0, ∀ a, μ.real (slopeEvent (fun ω => affineDecrease (S ω)) (M*s) c s q a) =
      μ.real (slopeEvent (fun ω => affineDecrease (S ω)) (M*s) c s q 0))
    (hi : ∃ᶠ s in atTop, (2*coverBase d^2) *
      contactProb μ (fun ω => affineDecrease (S ω)) M (witnessCap p C) c u q s 0 ≤ 1/2) :
    levelU μ hl (affineField S) p ≤ c := by
  have hdec := contact_decay hl hdet.speed hu hqP h hc hdep hlocal hstat hw hi
  exact upper_of_decay hl hdet.speed h hstat hdec (show 0 < 4*C by linarith [hdet.constant])
    (hdet.local_witness hu hq)

end
end FiniteRange.HJ
