import FiniteRange.HJ.ConeComparison
import FiniteRange.HJ.DomainRestriction
import FiniteRange.HJ.DoublingTests

noncomputable section

namespace FiniteRange.HJ

variable {d : ℕ}

theorem openCone_subset_positiveTime (x : Space d) (T M : ℝ) :
    openCone x T M ⊆ positiveTime d := fun _ h => ⟨Set.mem_univ _, h.1⟩

theorem closedCone_subset_closedStrip (x : Space d) (T M : ℝ) :
    closedCone x T M ⊆ closedStrip d T := fun _ h => ⟨Set.mem_univ _, h.1, h.2.1⟩

/-- D3 finite propagation for whole-space evolutions obtained by applying
the listed cone comparison theorem to the spatially Lipschitz solutions. -/
theorem localOrder_of_cauchy (X3 : ConeComparisonX3 d)
    {H : Hamiltonian d} {S : Evolution d} {P M L R : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hL : 0 ≤ L) (hLR : L ≤ R)
    (hc : Continuous (Function.uncurry H))
    (hH : ∀ y p q, ‖p‖ ≤ R → ‖q‖ ≤ R → |H p y-H q y| ≤ M*‖p-q‖)
    (θ : Modulus)
    (hmod : ∀ y z p, ‖p‖ ≤ R → |H p y-H p z| ≤ θ ‖y-z‖)
    (hsol : SolvesCauchy H S)
    (hspace : ∀ g : Space d → ℝ, SpatialLipschitz P g →
      ∀ t ≥ 0, SpatialLipschitz L (S t g)) :
    LocalOrder S P M := by
  intro g f hg hf t ht x hbase
  have hG := hsol g (spatialLipschitz_uniformContinuous hP hg)
  have hF := hsol f (spatialLipschitz_uniformContinuous hP hf)
  have hu : ContinuousOn (fun z => S z.2 g z.1) (closedCone x t M) :=
    (hG.2.2 t ht.le).continuousOn.mono (closedCone_subset_closedStrip x t M)
  have hw : ContinuousOn (fun z => S z.2 f z.1) (closedCone x t M) :=
    (hF.2.2 t ht.le).continuousOn.mono (closedCone_subset_closedStrip x t M)
  have hsub := subsolution_restrict_open hG.1.2.1 (isOpen_openCone x t M)
    (openCone_subset_positiveTime x t M)
  have hsup := supersolution_restrict_open hF.1.2.2 (isOpen_openCone x t M)
    (openCone_subset_positiveTime x t M)
  exact cone_comparison_of_projection X3 ht hM hL hLR hc hH θ hmod
    hu hw hsub hsup
    (fun z hz => hspace g hg z.2 hz.1.le)
    (fun z hz => hspace f hf z.2 hz.1.le)
    (fun y hy => by
      change S 0 g y ≤ S 0 f y
      have hgy : S 0 g y = g y := hG.2.1 y
      have hfy : S 0 f y = f y := hF.2.1 y
      rw [hgy, hfy]
      exact hbase y hy)

/-- Perturbing the Hamiltonian by at most e at relevant test momenta
preserves the upper inequality after subtracting e times time. -/
theorem subsolution_shift_hamiltonian {H K : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {e L : ℝ} (hD : IsOpen D)
    (hL : 0 ≤ L) (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x,z.2)))
    (hu : IsSubsolution H D u)
    (hHK : ∀ z ∈ D, ∀ p, ‖p‖ ≤ L → K p z.1-H p z.1 ≤ e) :
    IsSubsolution K D (fun z => u z-e*z.2) := by
  have hc : Continuous (fun z : SpaceTime d => -(e*z.2)) :=
    (continuous_const.mul continuous_snd).neg
  have hsem := hu.1.add hc.continuousOn.upperSemicontinuousOn
  change UpperSemicontinuousOn (fun z => u z + -(e*z.2)) D at hsem
  refine ⟨by simpa only [sub_eq_add_neg] using hsem, ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ y + e*y.2
  have ht : HasFDerivAt (fun y : SpaceTime d => e*y.2) (jet 0 e) z := by
    have h' := (hasFDerivAt_snd :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (Space d) ℝ) z).const_mul e
    apply h'.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    simp [jet_apply, plane]
  have hdψ := hd.add ht
  rw [jet_add, add_zero] at hdψ
  have hmψ : IsLocalMaxOn (fun y => u y-ψ y) D z := by
    rw [show (fun y => u y-ψ y) = (fun y => u y-e*y.2-φ y) by funext y; dsimp [ψ]; ring]
    exact hm
  have hp := upper_test_spatial_norm hL (hLip z hz) hdψ (hmψ.isLocalMax (hD.mem_nhds hz))
  have hψ : ContDiffAt ℝ 1 ψ z := hφ.add (contDiffAt_const.mul contDiffAt_snd)
  have hineq := hu.2 z hz ψ hψ p (r+e) hdψ hmψ
  linarith [hHK z hz p hp]

/-- The shifted lower inequality for the other perturbation direction. -/
theorem supersolution_shift_hamiltonian {H K : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {e L : ℝ} (hD : IsOpen D)
    (hL : 0 ≤ L) (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x,z.2)))
    (hu : IsSupersolution H D u)
    (hHK : ∀ z ∈ D, ∀ p, ‖p‖ ≤ L → H p z.1-K p z.1 ≤ e) :
    IsSupersolution K D (fun z => u z+e*z.2) := by
  have hc : Continuous (fun z : SpaceTime d => e*z.2) := continuous_const.mul continuous_snd
  have hsem := hu.1.add hc.continuousOn.lowerSemicontinuousOn
  change LowerSemicontinuousOn (fun z => u z+e*z.2) D at hsem
  refine ⟨hsem, ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ y - e*y.2
  have ht : HasFDerivAt (fun y : SpaceTime d => e*y.2) (jet 0 e) z := by
    have h' := (hasFDerivAt_snd :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (Space d) ℝ) z).const_mul e
    apply h'.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    simp [jet_apply, plane]
  have hdψ := hd.sub ht
  have he : jet p r - jet 0 e = jet p (r-e) := by
    apply ContinuousLinearMap.ext
    intro y
    simp [jet_apply, plane]
    ring
  rw [he] at hdψ
  have hmψ : IsLocalMinOn (fun y => u y-ψ y) D z := by
    rw [show (fun y => u y-ψ y) = (fun y => u y+e*y.2-φ y) by funext y; dsimp [ψ]; ring]
    exact hm
  have hp := lower_test_spatial_norm hL (hLip z hz) hdψ (hmψ.isLocalMin (hD.mem_nhds hz))
  have hψ : ContDiffAt ℝ 1 ψ z := hφ.sub (contDiffAt_const.mul contDiffAt_snd)
  have hineq := hu.2 z hz ψ hψ p (r-e) hdψ hmψ
  linarith [hHK z hz p hp]

/-- D3 perturbation for a pair of whole-space Lipschitz evolutions on
one domain of dependence. Both initial data may differ outside its base,
and only momenta through the projection radius are used. -/
theorem cone_perturbation (X3 : ConeComparisonX3 d)
    {H K : Hamiltonian d} {S U : Evolution d} {P L R M t e : ℝ}
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hLR : L ≤ R) (hM : 0 < M) (ht : 0 < t)
    (hcK : Continuous (Function.uncurry K))
    (hK : ∀ y p q, ‖p‖ ≤ R → ‖q‖ ≤ R → |K p y-K q y| ≤ M*‖p-q‖)
    (θ : Modulus)
    (hmod : ∀ y z p, ‖p‖ ≤ R → |K p y-K p z| ≤ θ ‖y-z‖)
    (hsolS : SolvesCauchy H S) (hsolU : SolvesCauchy K U)
    {g f : Space d → ℝ} (hg : SpatialLipschitz P g) (hf : SpatialLipschitz P f)
    (hspS : ∀ s ≥ 0, SpatialLipschitz L (S s g))
    (hspU : ∀ s ≥ 0, SpatialLipschitz L (U s f))
    (x : Space d)
    (hdata : ∀ y ∈ Metric.closedBall x (M*t), g y = f y)
    (hpert : ∀ y ∈ Metric.closedBall x (M*t), ∀ p, ‖p‖ ≤ R → |H p y-K p y| ≤ e) :
    |S t g x-U t f x| ≤ e*t := by
  let D := openCone x t M
  let C := closedCone x t M
  have hD : IsOpen D := isOpen_openCone x t M
  have hS := hsolS g (spatialLipschitz_uniformContinuous hP hg)
  have hU := hsolU f (spatialLipschitz_uniformContinuous hP hf)
  let u : SpaceTime d → ℝ := fun z => S z.2 g z.1
  let w : SpaceTime d → ℝ := fun z => U z.2 f z.1
  have huc : ContinuousOn u C :=
    (hS.2.2 t ht.le).continuousOn.mono (closedCone_subset_closedStrip x t M)
  have hwc : ContinuousOn w C :=
    (hU.2.2 t ht.le).continuousOn.mono (closedCone_subset_closedStrip x t M)
  have hsubS := subsolution_restrict_open hS.1.2.1 hD
    (openCone_subset_positiveTime x t M)
  have hsupS := supersolution_restrict_open hS.1.2.2 hD
    (openCone_subset_positiveTime x t M)
  have hsubU := subsolution_restrict_open hU.1.2.1 hD
    (openCone_subset_positiveTime x t M)
  have hsupU := supersolution_restrict_open hU.1.2.2 hD
    (openCone_subset_positiveTime x t M)
  have hUsp : ∀ z ∈ D, SpatialLipschitz L (fun y => w (y,z.2)) :=
    fun z hz => hspU z.2 hz.1.le
  have hSsp : ∀ z ∈ D, SpatialLipschitz L (fun y => u (y,z.2)) :=
    fun z hz => hspS z.2 hz.1.le
  have hball : ∀ z ∈ D, z.1 ∈ Metric.closedBall x (M*t) := by
    intro z hz
    have hh : ‖z.1-x‖ < M*(t-z.2) := hz.2.2
    have hz0 : 0 ≤ z.2 := hz.1.le
    rw [Metric.mem_closedBall, dist_eq_norm]
    nlinarith [mul_nonneg hM.le hz0]
  have hsub' := subsolution_shift_hamiltonian hD hL hSsp hsubS
    (fun z hz p hp => by
      have h := (abs_le.mp (hpert z.1 (hball z hz) p (hp.trans hLR))).1
      linarith)
  have hsup' := supersolution_shift_hamiltonian hD hL hSsp hsupS
    (fun z hz p hp => (abs_le.mp (hpert z.1 (hball z hz) p (hp.trans hLR))).2)
  have hshiftc : Continuous (fun z : SpaceTime d => e*z.2) := continuous_const.mul continuous_snd
  have hbaseLower : ∀ y ∈ Metric.closedBall x (M*t), u (y,0)-e*0 ≤ w (y,0) := by
    intro y hy
    have h := hS.2.1 y
    have h' := hU.2.1 y
    change u (y,0) = g y at h
    change w (y,0) = f y at h'
    rw [h,h',mul_zero,sub_zero,hdata y hy]
  have hbaseUpper : ∀ y ∈ Metric.closedBall x (M*t), w (y,0) ≤ u (y,0)+e*0 := by
    intro y hy
    have h := hS.2.1 y
    have h' := hU.2.1 y
    change u (y,0) = g y at h
    change w (y,0) = f y at h'
    rw [h,h',mul_zero,add_zero,hdata y hy]
  have hleft := cone_comparison_of_projection X3 ht hM hL hLR hcK hK θ hmod
    (huc.sub hshiftc.continuousOn) hwc hsub' hsupU
    (fun z hz => by
      change SpatialLipschitz L (fun y => u (y,z.2)-e*z.2)
      simpa only [sub_eq_add_neg] using spatialLipschitz_add_const (hSsp z hz) (-(e*z.2)))
    hUsp hbaseLower
  have hright := cone_comparison_of_projection X3 ht hM hL hLR hcK hK θ hmod
    hwc (huc.add hshiftc.continuousOn) hsubU hsup'
    hUsp (fun z hz => spatialLipschitz_add_const (hSsp z hz) (e*z.2)) hbaseUpper
  change S t g x-e*t ≤ U t f x at hleft
  change U t f x ≤ S t g x+e*t at hright
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The affine decrease is 1-Lipschitz in the Hamiltonian on the
restricted domain, whenever the corresponding plane evolutions satisfy
the perturbation bound just proved. -/
theorem affineDecrease_hamiltonian_bound {S U : Evolution d} {e t : ℝ} (ht : 0 < t)
    (x p : Space d) (h : |S t (plane p) x - U t (plane p) x| ≤ e*t) :
    |affineDecrease S t x p-affineDecrease U t x p| ≤ e := by
  unfold affineDecrease decrease
  rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  rw [show plane p x-S t (plane p) x-(plane p x-U t (plane p) x) =
    -(S t (plane p) x-U t (plane p) x) by ring, abs_neg]
  exact h

end FiniteRange.HJ
