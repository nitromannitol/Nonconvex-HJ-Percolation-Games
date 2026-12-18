import FiniteRange.HJ.Perron
import FiniteRange.HJ.DoublingTests

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- Time translation and the addition of a constant preserve upper tests
for the autonomous Hamiltonian. -/
theorem subsolution_time_translate {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hD : IsOpen D) (hu : IsSubsolution H D u)
    (h c : ℝ) :
    IsSubsolution H {z | (z.1, z.2 + h) ∈ D}
      (fun z => u (z.1, z.2 + h) + c) := by
  let a : SpaceTime d := (0,h)
  let τ : SpaceTime d → SpaceTime d := fun z => z + a
  let κ : SpaceTime d → SpaceTime d := fun z => z - a
  let D' := τ ⁻¹' D
  have hτ : Continuous τ := continuous_id.add continuous_const
  have hκ : Continuous κ := continuous_id.sub continuous_const
  have hD' : IsOpen D' := hD.preimage hτ
  have hτeq : ∀ z : SpaceTime d, τ z = (z.1, z.2 + h) := by
    intro z
    apply Prod.ext <;> simp [τ, a]
  have hD'eq : D' = {z | (z.1, z.2 + h) ∈ D} := by
    ext z
    simp [D', hτeq]
  rw [← hD'eq]
  have heq : (fun z : SpaceTime d => u (z.1, z.2 + h) + c) =
      fun z => u (τ z) + c := by funext z; rw [hτeq]
  rw [heq]
  have hsem := (hu.1.comp hτ.continuousOn (show MapsTo τ D' D from fun _ hz => hz)).add
    (upperSemicontinuousOn_const (z := c))
  change UpperSemicontinuousOn (fun z => u (τ z) + c) D' at hsem
  refine ⟨hsem, ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ (κ y) - c
  have hκτ : κ (τ z) = z := by simp [κ, τ]
  have hκd : HasFDerivAt κ (ContinuousLinearMap.id ℝ (SpaceTime d)) (τ z) :=
    (hasFDerivAt_id (τ z)).sub_const a
  have hκs : ContDiffAt ℝ 1 κ (τ z) := by unfold κ; fun_prop
  have hψs : ContDiffAt ℝ 1 ψ (τ z) := by
    have hφ' : ContDiffAt ℝ 1 φ (κ (τ z)) := by rwa [hκτ]
    exact (hφ'.comp (τ z) hκs).sub contDiffAt_const
  have hψd : HasFDerivAt ψ (jet p r) (τ z) := by
    have hd' : HasFDerivAt φ (jet p r) (κ (τ z)) := by rwa [hκτ]
    simpa [ψ, Function.comp_def] using (hd'.comp (τ z) hκd).sub_const c
  have hl := hm.isLocalMax (hD'.mem_nhds hz)
  rw [← hκτ] at hl
  have hl' := hl.comp_continuous hκ.continuousAt
  have he : (fun y => u (τ (κ y)) + c - φ (κ y)) =
      fun y => u y - ψ y := by
    funext y
    have hy : τ (κ y) = y := by simp [τ, κ]
    rw [hy]
    dsimp [ψ]
    ring
  change IsLocalMax (fun y => u (τ (κ y)) + c - φ (κ y)) (τ z) at hl'
  rw [he] at hl'
  have hh := hu.2 (τ z) hz ψ hψs p r hψd (hl'.on D)
  simpa [hτeq] using hh

/-- Spatial argument unchanged, so a forward time translate is a
subsolution throughout the positive-time domain. -/
theorem subsolution_forward_translate {H : Hamiltonian d} {u : SpaceTime d → ℝ}
    (hu : IsSubsolution H (positiveTime d) u) {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    IsSubsolution H (positiveTime d) (fun z => u (z.1, z.2 + h) + c) := by
  have hD : IsOpen (positiveTime d) := isOpen_univ.prod isOpen_Ioi
  apply subsolution_restrict_open (subsolution_time_translate hD hu h c) hD
  intro z hz
  exact ⟨Set.mem_univ _, add_pos_of_pos_of_nonneg hz.2 hh⟩

/-- Forward translation of the upper Perron envelope. This is one of the
two time-Lipschitz inequalities in D2. The competitor is its shifted
translate maximized with the lower barrier. -/
theorem perron_forward_time_bound {H : Hamiltonian d} {g : Space d → ℝ} {A : ℝ}
    (hA : 0 ≤ A)
    (hsub : IsSubsolution H (positiveTime d) (fun z => g z.1 - A * z.2))
    {u : SpaceTime d → ℝ}
    (hu : PerronCandidate H (positiveTime d)
      (fun z => g z.1 - A * z.2) (fun z => g z.1 + A * z.2) u)
    (hmax : ∀ v, PerronCandidate H (positiveTime d)
      (fun z => g z.1 - A * z.2) (fun z => g z.1 + A * z.2) v →
      ∀ z ∈ positiveTime d, v z ≤ u z)
    (x : Space d) {t h : ℝ} (ht : 0 < t) (hh : 0 ≤ h) :
    u (x, t + h) - u (x, t) ≤ A * h := by
  let lo : SpaceTime d → ℝ := fun z => g z.1 - A * z.2
  let hi : SpaceTime d → ℝ := fun z => g z.1 + A * z.2
  let v : SpaceTime d → ℝ := fun z => max (lo z) (u (z.1, z.2 + h) + (-A * h))
  have hsubv : IsSubsolution H (positiveTime d) v :=
    subsolution_max hsub (subsolution_forward_translate hu.1 hh (-A*h))
  have hv : PerronCandidate H (positiveTime d) lo hi v := by
    refine ⟨hsubv, ?_⟩
    intro z hz
    refine ⟨le_max_left _ _, max_le ?_ ?_⟩
    · change g z.1 - A * z.2 ≤ g z.1 + A * z.2
      have hz0 : 0 ≤ z.2 := hz.2.le
      nlinarith [mul_nonneg hA hz0]
    · have hz' : (z.1, z.2 + h) ∈ positiveTime d := by
        exact ⟨Set.mem_univ _, add_pos_of_pos_of_nonneg hz.2 hh⟩
      have hb := (hu.2 _ hz').2
      change u (z.1, z.2 + h) ≤ g z.1 + A * (z.2 + h) at hb
      change u (z.1, z.2 + h) + (-A * h) ≤ g z.1 + A * z.2
      linarith
  have hmaxle := le_max_right (lo (x,t)) (u (x,t+h) + (-A*h))
  have h' := hmax v hv (x,t) ⟨Set.mem_univ _, ht⟩
  change v (x,t) ≤ u (x,t) at h'
  change u (x,t+h) + (-A*h) ≤ v (x,t) at hmaxle
  linarith

end FiniteRange.HJ
