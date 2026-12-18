import FiniteRange.HJ.TrapCone
import FiniteRange.HJ.DomainRestriction

noncomputable section

namespace FiniteRange.HJ

variable {d : ℕ}

/-- The exact C2 error bound, using the bounded-cylinder conclusion of D1.
The Hamiltonian values in the two test ranges are the consequences of the
locally dominant Poisson type in C1. -/
theorem trap_error_of_cylinder_order {H : Hamiltonian d} {S : Evolution d}
    (hcomparison : CylinderOrder H) (hsol : SolvesCauchy H S)
    {x z : Space d} {T D m P c : ℝ} {f : Space d → ℝ}
    (hT : 0 < T) (_hD : 0 < D) (hDT : D ≤ T / 2)
    (hP : 0 ≤ P) (hPm : P ≤ m - 2) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hf : SpatialLipschitz P f) (hz : ‖x - z‖ ≤ D)
    (haway : ∀ y ∈ Metric.ball x T, y ≠ z → ∀ p, ‖p‖ = m → H p y = c)
    (hat : ∀ p, ‖p‖ ≤ m → H p z = c)
    (htrace : ∀ y s, 0 ≤ s → s ≤ T → f y - s ≤ S s f y ∧ S s f y ≤ f y) :
    ∀ s, 0 ≤ s → s ≤ T → |S s f x - f x + c * s| ≤ (m + P) * D := by
  have hm : 0 ≤ m := by linarith
  let u : SpaceTime d → ℝ := fun y => S y.2 f y.1
  let vLower := trapCone z (f z) (-m) (-c)
  let vUpper := trapCone z (f z) m (-c)
  have hu := hsol f (spatialLipschitz_uniformContinuous hP hf)
  have hcu : ContinuousOn u (closedCylinder x T) :=
    (hu.2.2 T hT.le).continuousOn.mono (closedCylinder_subset_closedStrip x T)
  have hsub := subsolution_restrict_open hu.1.2.1 (isOpen_openCylinder x T)
    (openCylinder_subset_positiveTime x T)
  have hsup := supersolution_restrict_open hu.1.2.2 (isOpen_openCylinder x T)
    (openCylinder_subset_positiveTime x T)
  have hconeLower : IsViscositySolution H (openCylinder x T) vLower := by
    apply trapCone_solution (isOpen_openCylinder x T)
    · intro y hy hnez p hp
      exact haway y.1 hy.1 hnez p (by simpa [abs_of_nonneg hm] using hp)
    · intro y hy heq p hp
      rw [heq]
      exact hat p (by simpa [abs_of_nonneg hm] using hp)
  have hconeUpper : IsViscositySolution H (openCylinder x T) vUpper := by
    apply trapCone_solution (isOpen_openCylinder x T)
    · intro y hy hnez p hp
      exact haway y.1 hy.1 hnez p (by simpa [abs_of_nonneg hm] using hp)
    · intro y hy heq p hp
      rw [heq]
      exact hat p (by simpa [abs_of_nonneg hm] using hp)
  have hcLower : Continuous vLower := by unfold vLower trapCone; fun_prop
  have hcUpper : Continuous vUpper := by unfold vUpper trapCone; fun_prop
  have hinitial : ∀ y : Space d, vLower (y, 0) ≤ u (y, 0) ∧
      u (y, 0) ≤ vUpper (y, 0) := by
    intro y
    have h := abs_le.mp (hf y z)
    have hmul := mul_le_mul_of_nonneg_right (show P ≤ m by linarith) (norm_nonneg (y - z))
    have h0 := hu.2.1 y
    change S 0 f y = f y at h0
    change f z + (-m) * ‖y - z‖ + (-c) * 0 ≤ S 0 f y ∧
      S 0 f y ≤ f z + m * ‖y - z‖ + (-c) * 0
    rw [h0]
    constructor <;> linarith
  have hside : ∀ y : Space d, ‖y - x‖ = T → ∀ s ∈ Set.Icc 0 T,
      vLower (y, s) ≤ u (y, s) ∧ u (y, s) ≤ vUpper (y, s) := by
    intro y hy s hs
    have hLip := abs_le.mp (hf y z)
    have htriangle := norm_add_le (y - z) (z - x)
    rw [show y - z + (z - x) = y - x by abel, hy, norm_sub_rev z x] at htriangle
    have hdist : T / 2 ≤ ‖y - z‖ := by linarith
    have hsep : T ≤ (m - P) * ‖y - z‖ := by
      calc
        T ≤ 2 * ‖y - z‖ := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hb := htrace y s hs.1 hs.2
    change f z + (-m) * ‖y - z‖ + (-c) * s ≤ S s f y ∧
      S s f y ≤ f z + m * ‖y - z‖ + (-c) * s
    constructor <;> nlinarith [hLip.1, hLip.2, hb.1, hb.2, hs.2,
      mul_nonneg hc0 hs.1, mul_le_mul_of_nonneg_right hc1 hs.1]
  have hl := hcomparison x T hT vLower u hcLower.continuousOn hcu hconeLower.2.1 hsup
    (fun y _ => (hinitial y).1) (fun y hy s hs => (hside y hy s hs).1)
  have hh := hcomparison x T hT u vUpper hcu hcUpper.continuousOn hsub hconeUpper.2.2
    (fun y _ => (hinitial y).2) (fun y hy s hs => (hside y hy s hs).2)
  intro s hs hsT
  have hxs : (x, s) ∈ closedCylinder x T := by
    exact ⟨by simpa [Metric.mem_closedBall] using hT.le, hs, hsT⟩
  have hlow := hl (x, s) hxs
  have hhigh := hh (x, s) hxs
  change f z + (-m) * ‖x - z‖ + (-c) * s ≤ S s f x at hlow
  change S s f x ≤ f z + m * ‖x - z‖ + (-c) * s at hhigh
  exact cone_sandwich_error hP hm hf hz (by linarith) (by linarith)

end FiniteRange.HJ
