import FiniteRange.Shared.AllCenters
import FiniteRange.Shared.Selection
import FiniteRange.Shared.Reflection

/-! Sampling for the HJ boundary proof. The auxiliary event can include
the exterior lower estimate or be the whole space. -/
open Filter Set MeasureTheory ProbabilityTheory Topology Metric
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d n : ℕ} {X : Observation d Ω} {H : Ω → Hamiltonian d}
  {J M P ρ a b c η k : ℝ} {p : Space d}

theorem boundary_sample (h : AffineLaw μ X) (hn : n+1 ≠ 0)
    (htan : TangentConvergence μ (reversedField X) hn)
    (prev : ∀ h' : n ≠ 0, levelU μ h' X = levelV μ h' X)
    (ha : ¬ Plateau (levelV μ hn X) a) (hp : levelV μ hn X p = a)
    (hab : a < b) (hbc : b < c) (hhigh : c+η < levelU μ hn X p) (hak : a < k)
    (hM : 1 ≤ M) (hJ : 1 ≤ J) (hP : 1 ≤ P)
    (Q : Finset (Space d)) (hq : ∀ q ∈ Q, ‖q‖ ≤ P)
    (hlow : ∀ q ∈ Q, levelV μ hn X q = a ∨ levelU μ hn X q < b)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hloc : ∀ q ∈ Q, ∀ t > 0, ∀ x, MeasurableSet[restrictionSigma H (closedBall x (M*t))]
      {ω | b+(c-b)/4 < X q t x ω})
    {Aux : ℝ → Ω → Prop} (haux : LogTail (n+1) (fun t => μ.real {ω | ¬ Aux t ω})) :
    ∃ᶠ T : ℝ in atTop, ∃ ω, c+η < X p T 0 ω ∧
      GoodAnnulus X M J ((b+c)/2) Q T ω ∧ Aux T ω ∧ (∃ᶠ t : ℝ in atTop, X p t 0 ω < k) := by
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hn
  have hv := active_lower h hn htan
  have he := good_annulus h hM hJ hP
    (show b+(c-b)/4 < (b+c)/2 by linarith) Q hq
    (fun q hq' => previous_error h prev
      (low_slope h hn hv ha hab (hlow q hq')) (by linarith)) hdep hloc
  have hp' := hv p (fun heq => ha ⟨p,by rwa [← hp]⟩)
  rw [hp] at hp'
  have hae := ae_frequent_low hp' hak
  have hgood : ∀ᶠ z in R.good μ, GoodAnnulus X M J ((b+c)/2) Q z.1 z.2 :=
    (R.eventually_iff μ).mpr he
  have hgood' : ∀ᶠ z in R.good μ, Aux z.1 z.2 := (R.eventually_iff μ).mpr haux
  exact high_environment (h.bounded_origin R p) hhigh (hgood.and (hgood'.and (R.of_ae hae)))

end FiniteRange.HJ
