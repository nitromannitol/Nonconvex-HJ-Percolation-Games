import FiniteRange.HJ.Viscosity

namespace FiniteRange.HJ

variable {d : ℕ}

/-- Restriction to a smaller open domain preserves upper viscosity tests. -/
theorem subsolution_restrict_open {H : Hamiltonian d} {D D' : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hu : IsSubsolution H D u)
    (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsSubsolution H D' u := by
  refine ⟨hu.1.mono hsub, ?_⟩
  intro z hz φ hφ p r hd hm
  exact hu.2 z (hsub hz) φ hφ p r hd ((hm.isLocalMax (hD'.mem_nhds hz)).on D)

/-- Restriction to a smaller open domain preserves lower viscosity tests. -/
theorem supersolution_restrict_open {H : Hamiltonian d} {D D' : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hu : IsSupersolution H D u)
    (hD' : IsOpen D') (hsub : D' ⊆ D) :
    IsSupersolution H D' u := by
  refine ⟨hu.1.mono hsub, ?_⟩
  intro z hz φ hφ p r hd hm
  exact hu.2 z (hsub hz) φ hφ p r hd ((hm.isLocalMin (hD'.mem_nhds hz)).on D)

def openCylinder (x : Space d) (T : ℝ) : Set (SpaceTime d) :=
  Metric.ball x T ×ˢ Set.Ioo 0 T

def closedCylinder (x : Space d) (T : ℝ) : Set (SpaceTime d) :=
  Metric.closedBall x T ×ˢ Set.Icc 0 T

theorem isOpen_openCylinder (x : Space d) (T : ℝ) :
    IsOpen (openCylinder x T) := Metric.isOpen_ball.prod isOpen_Ioo

theorem openCylinder_subset_positiveTime (x : Space d) (T : ℝ) :
    openCylinder x T ⊆ positiveTime d := fun _ h => ⟨Set.mem_univ _, h.2.1⟩

theorem closedCylinder_subset_closedStrip (x : Space d) (T : ℝ) :
    closedCylinder x T ⊆ closedStrip d T := fun _ h => ⟨Set.mem_univ _, h.2⟩

/-- The bounded-cylinder conclusion of D1 for the continuous solution class.
This is an internal comparison obligation, to be proved by doubling variables. -/
def CylinderOrder (H : Hamiltonian d) : Prop :=
  ∀ (x : Space d) (T : ℝ), 0 < T → ∀ u w : SpaceTime d → ℝ,
    ContinuousOn u (closedCylinder x T) → ContinuousOn w (closedCylinder x T) →
    IsSubsolution H (openCylinder x T) u → IsSupersolution H (openCylinder x T) w →
    (∀ y ∈ Metric.closedBall x T, u (y, 0) ≤ w (y, 0)) →
    (∀ y : Space d, ‖y - x‖ = T → ∀ s ∈ Set.Icc 0 T, u (y, s) ≤ w (y, s)) →
    ∀ z ∈ closedCylinder x T, u z ≤ w z

end FiniteRange.HJ
