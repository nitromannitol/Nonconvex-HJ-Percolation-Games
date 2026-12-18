import FiniteRange.HJ.SpatialGauge
import FiniteRange.HJ.CylinderComparison

noncomputable section

namespace FiniteRange.HJ

open Set
open scoped RealInnerProductSpace

variable {d : ℕ}

theorem jet_sub (p q : Space d) (r s : ℝ) :
    jet p r - jet q s = jet (p - q) (r - s) := by
  rw [sub_eq_add_neg, jet_neg, jet_add]
  simp only [sub_eq_add_neg]

/-- Shifting a subsolution down by spatial localization and a time penalty
preserves the inequality when the momentum perturbation costs at most η.
The estimate is needed only at upper test momenta of the original function. -/
theorem localized_subsolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {δ η : ℝ} {Q : Set (Space d)}
    (hD : IsOpen D) (hu : IsSubsolution H D u)
    (hQ : UpperTestMomentum u D Q)
    (hH : ∀ z ∈ D, ∀ q ∈ Q,
      |H (q - δ • gaugeMomentum z.1) z.1 - H q z.1| ≤ η) :
    IsSubsolution H D (fun z => u z - localization δ η z) := by
  have hloc : Continuous (localization (d := d) δ η) := by
    unfold localization spatialGauge
    fun_prop
  have hsem := hu.1.add hloc.neg.continuousOn.upperSemicontinuousOn
  change UpperSemicontinuousOn (fun z => u z + -localization δ η z) D at hsem
  refine ⟨by simpa only [sub_eq_add_neg] using hsem, ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ y + localization δ η y
  have hψ : ContDiffAt ℝ 1 ψ z := hφ.add (localization_contDiffAt δ η z)
  have hdψ := hd.add (localization_derivative δ η z)
  rw [jet_add] at hdψ
  have hcontact : IsLocalMaxOn (fun y => u y - ψ y) D z := by
    rw [show (fun y => u y - ψ y) = (fun y => u y - localization δ η y - φ y) by
      funext y; dsimp [ψ]; ring]
    exact hm
  have hmem := hQ z hz ψ _ _ hdψ (hcontact.isLocalMax (hD.mem_nhds hz))
  have hbound := (abs_le.mp (hH z hz _ hmem)).2
  rw [add_sub_cancel_right] at hbound
  have hin := hu.2 z hz ψ hψ _ _ hdψ hcontact
  linarith

/-- The corresponding upward localization of a supersolution. -/
theorem localized_supersolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {w : SpaceTime d → ℝ} {δ η : ℝ} {Q : Set (Space d)}
    (hD : IsOpen D) (hw : IsSupersolution H D w)
    (hQ : LowerTestMomentum w D Q)
    (hH : ∀ z ∈ D, ∀ q ∈ Q,
      |H (q + δ • gaugeMomentum z.1) z.1 - H q z.1| ≤ η) :
    IsSupersolution H D (fun z => w z + localization δ η z) := by
  have hloc : Continuous (localization (d := d) δ η) := by
    unfold localization spatialGauge
    fun_prop
  have hsem := hw.1.add hloc.continuousOn.lowerSemicontinuousOn
  change LowerSemicontinuousOn (fun z => w z + localization δ η z) D at hsem
  refine ⟨hsem, ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ y - localization δ η y
  have hψ : ContDiffAt ℝ 1 ψ z := hφ.sub (localization_contDiffAt δ η z)
  have hdψ := hd.sub (localization_derivative δ η z)
  rw [jet_sub] at hdψ
  have hcontact : IsLocalMinOn (fun y => w y - ψ y) D z := by
    rw [show (fun y => w y - ψ y) = (fun y => w y + localization δ η y - φ y) by
      funext y; dsimp [ψ]; ring]
    exact hm
  have hmem := hQ z hz ψ _ _ hdψ (hcontact.isLocalMin (hD.mem_nhds hz))
  have hbound := (abs_le.mp (hH z hz _ hmem)).1
  rw [sub_add_cancel] at hbound
  have hin := hw.2 z hz ψ hψ _ _ hdψ hcontact
  linarith

/-- A uniform momentum modulus on a specified set. -/
def UniformMomentumContinuityOn (H : Hamiltonian d) (Q : Set (Space d)) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x p q,
    p ∈ Q → q ∈ Q → ‖p - q‖ ≤ δ → |H p x - H q x| ≤ η

theorem gaugeMomentum_scaled_norm_le {δ : ℝ} (hδ : 0 ≤ δ) (x : Space d) :
    ‖δ • gaugeMomentum x‖ ≤ δ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  exact mul_le_of_le_one_right hδ (gaugeMomentum_norm_le x)

/-- Uniform momentum continuity over the whole momentum space gives the
upward localization hypothesis for every sub/sup solution, including
non-Lipschitz solutions. -/
theorem localized_supersolution_global {H : Hamiltonian d}
    (hH : UniformMomentumContinuityOn H Set.univ)
    {D : Set (SpaceTime d)} (hD : IsOpen D)
    {w : SpaceTime d → ℝ} (hw : IsSupersolution H D w) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ →
      IsSupersolution H D (fun z => w z + localization δ η z) := by
  obtain ⟨δ₀, hδ₀, hmod⟩ := hH η hη
  refine ⟨δ₀, hδ₀, fun δ hδ hδb => localized_supersolution hD hw
    (Q := Set.univ) (fun _ _ _ _ _ _ _ => Set.mem_univ _) ?_⟩
  intro z hz q hq
  apply hmod z.1 _ _ (Set.mem_univ _) (Set.mem_univ _)
  rw [add_sub_cancel_left]
  exact (gaugeMomentum_scaled_norm_le hδ z.1).trans hδb

/-- When the supersolution is spatially L-Lipschitz, the momentum modulus
on the ball L+1 is sufficient for the upward localization. -/
theorem localized_supersolution_lipschitz {H : Hamiltonian d} {L : ℝ}
    (hL : 0 ≤ L) (hH : UniformMomentumContinuityOn H {p | ‖p‖ ≤ L + 1})
    {D : Set (SpaceTime d)} (hD : IsOpen D)
    {w : SpaceTime d → ℝ} (hw : IsSupersolution H D w)
    (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => w (x, z.2))) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ →
      IsSupersolution H D (fun z => w z + localization δ η z) := by
  obtain ⟨δ₀, hδ₀, hmod⟩ := hH η hη
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro δ hδ hδb
  have hδ1 := hδb.trans (min_le_right δ₀ 1)
  apply localized_supersolution hD hw (lowerTestMomentum_of_lipschitz hL hLip)
  intro z hz q hq
  change ‖q‖ ≤ L at hq
  have hg := gaugeMomentum_scaled_norm_le hδ z.1
  have hp : ‖q + δ • gaugeMomentum z.1‖ ≤ L + 1 :=
    (norm_add_le _ _).trans (by linarith)
  apply hmod z.1 _ _ hp (show ‖q‖ ≤ L + 1 from hq.trans (by linarith))
  rw [add_sub_cancel_left]
  exact hg.trans (hδb.trans (min_le_left _ _))

/-- The same estimate when the Lipschitz side is the subsolution. -/
theorem localized_subsolution_lipschitz {H : Hamiltonian d} {L : ℝ}
    (hL : 0 ≤ L) (hH : UniformMomentumContinuityOn H {p | ‖p‖ ≤ L + 1})
    {D : Set (SpaceTime d)} (hD : IsOpen D)
    {u : SpaceTime d → ℝ} (hu : IsSubsolution H D u)
    (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x, z.2))) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ →
      IsSubsolution H D (fun z => u z - localization δ η z) := by
  obtain ⟨δ₀, hδ₀, hmod⟩ := hH η hη
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, min_le_right _ _, ?_⟩
  intro δ hδ hδb
  have hδ1 := hδb.trans (min_le_right δ₀ 1)
  apply localized_subsolution hD hu (upperTestMomentum_of_lipschitz hL hLip)
  intro z hz q hq
  change ‖q‖ ≤ L at hq
  have hg := gaugeMomentum_scaled_norm_le hδ z.1
  have hp : ‖q - δ • gaugeMomentum z.1‖ ≤ L + 1 :=
    (norm_sub_le _ _).trans (by linarith)
  apply hmod z.1 _ _ hp (show ‖q‖ ≤ L + 1 from hq.trans (by linarith))
  rw [sub_sub_cancel_left, norm_neg]
  exact hg.trans (hδb.trans (min_le_left _ _))

end FiniteRange.HJ
