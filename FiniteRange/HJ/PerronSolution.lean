import FiniteRange.HJ.CoerciveBounds

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology NNReal

variable {d : ℕ}

/-- Equality on the domain also preserves the lower viscosity tests. -/
theorem supersolution_congr {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u v : SpaceTime d → ℝ} (h : IsSupersolution H D u) (he : Set.EqOn u v D) :
    IsSupersolution H D v := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact LowerSemicontinuousWithinAt.congr_of_eventuallyEq (h.1 z hz) hz
      he.eventuallyEq_nhdsWithin
  · intro z hz φ hφ p r hd hm
    exact h.2 z hz φ hφ p r hd
      (hm.congr (he.symm.eventuallyEq_nhdsWithin.sub (EventuallyEq.refl _ _)) hz)

/-- Combining uniform spatial and temporal Lipschitz constants gives
uniform continuity on the entire nonnegative-time half-space. -/
theorem spaceTime_lipschitz {u : SpaceTime d → ℝ} {L A : ℝ}
    (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hspace : ∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t)))
    (htime : ∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t|) :
    LipschitzOnWith (⟨L+A, add_nonneg hL hA⟩ : ℝ≥0) u {z | 0 ≤ z.2} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro z hz y hy
  change dist (u z) (u y) ≤ (L+A)*dist z y
  rw [Real.dist_eq]
  have hsplit : |u z-u y| ≤ |u z-u (y.1,z.2)| + |u (y.1,z.2)-u y| :=
    abs_sub_le _ _ _
  have hs := hspace z.2 hz z.1 y.1
  have ht := htime y.1 z.2 y.2 hz hy
  have hdist₁ : ‖z.1-y.1‖ ≤ dist z y := by
    change ‖z.1-y.1‖ ≤ max (dist z.1 y.1) (dist z.2 y.2)
    rw [← dist_eq_norm]
    exact le_max_left _ _
  have hdist₂ : |z.2-y.2| ≤ dist z y := by
    change |z.2-y.2| ≤ max (dist z.1 y.1) (dist z.2 y.2)
    rw [← Real.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ _ := hsplit
    _ ≤ L*‖z.1-y.1‖ + A*|z.2-y.2| := add_le_add hs ht
    _ ≤ L*dist z y + A*dist z y := add_le_add
      (mul_le_mul_of_nonneg_left hdist₁ hL) (mul_le_mul_of_nonneg_left hdist₂ hA)
    _ = _ := by ring

/-- D2/F1. For Lipschitz initial data and the coercive gap, the authorized
Perron theorem together with the proved time and spatial bounds constructs
a viscosity solution on the whole space with explicit uniform estimates. -/
theorem coercive_cauchy_solution (X1 : PerronX1 d) (H : Hamiltonian d)
    (hH : Continuous (Function.uncurry H))
    {g : Space d → ℝ} {P A L : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A) (hPL : P < L)
    (hg : SpatialLipschitz P g)
    (hbound : ∀ p x, ‖p‖ ≤ P → |H p x| ≤ A)
    (hcoer : ∀ p x, L ≤ ‖p‖ → A+1 ≤ H p x) :
    ∃ u : SpaceTime d → ℝ, IsCauchySolution H g u ∧
      (∀ x t, 0 ≤ t → |u (x,t)-g x| ≤ A*t) ∧
      (∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t))) ∧
      (∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t|) := by
  have hL : 0 ≤ L := hP.trans hPL.le
  let D := positiveTime d
  let lo : SpaceTime d → ℝ := fun z => g z.1 - A*z.2
  let hi : SpaceTime d → ℝ := fun z => g z.1 + A*z.2
  let v := perronEnvelope H D lo hi
  have hD : IsOpen D := isOpen_univ.prod isOpen_Ioi
  have hgc := (spatialLipschitz_uniformContinuous hP hg).continuous
  have hlo : Continuous lo := by unfold lo; fun_prop
  have hhi : Continuous hi := by unfold hi; fun_prop
  have hsub : IsSubsolution H D lo :=
    time_lower_barrier hD hP hg (fun p x hp => (abs_le.mp (hbound p x hp)).2)
  have hsup : IsSupersolution H D hi :=
    time_upper_barrier hD hP hg (fun p x hp => (abs_le.mp (hbound p x hp)).1)
  have hord : ∀ z ∈ D, lo z ≤ hi z := by
    intro z hz
    have ht : 0 ≤ z.2 := hz.2.le
    dsimp [lo, hi]
    nlinarith [mul_nonneg hA ht]
  obtain ⟨hvc, hvl⟩ := perron_maximal_subsolution X1 hD hH hlo.continuousOn
    hhi.continuousOn hsub hsup hord
  change PerronCandidate H D lo hi v at hvc
  change IsSupersolution H D (lowerEnvelope D v) at hvl
  have hmax : ∀ w, PerronCandidate H D lo hi w → ∀ z ∈ D, w z ≤ v z :=
    fun _ hw z hz => le_perronEnvelope hw hz
  have hvtime : ∀ x s t, 0 < s → 0 < t → |v (x,s)-v (x,t)| ≤ A*|s-t| :=
    fun x s t hs ht => perron_time_lipschitz hA hgc hsub hvc hmax x hs ht
  have hvbar : ∀ x t, 0 < t → g x-A*t ≤ v (x,t) ∧ v (x,t) ≤ g x+A*t :=
    fun x t ht => hvc.2 (x,t) ⟨Set.mem_univ _, ht⟩
  have hgrad := coercive_upper_test_bound hvc.1 hvtime hcoer
  have hvspace := spatial_bound_from_upper_tests hA hP hPL hg hvc.1.1 hvbar hvtime hgrad
  let u : SpaceTime d → ℝ := fun z => if 0 < z.2 then v z else g z.1
  have htrace : ∀ x, u (x,0) = g x := by intro x; simp [u]
  have hubar : ∀ x t, 0 ≤ t → |u (x,t)-g x| ≤ A*t := by
    intro x t ht
    by_cases htp : 0 < t
    · have h := hvbar x t htp
      change |(if 0 < t then v (x,t) else g x)-g x| ≤ A*t
      rw [if_pos htp]
      exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    · have htz : t = 0 := le_antisymm (le_of_not_gt htp) ht
      subst t
      simp [u]
  have huspace : ∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t)) := by
    intro t ht
    by_cases htp : 0 < t
    · simpa [u, htp] using hvspace t htp
    · have htz : t = 0 := le_antisymm (le_of_not_gt htp) ht
      subst t
      intro x y
      change |u (x,0)-u (y,0)| ≤ _
      rw [htrace, htrace]
      exact (hg x y).trans (mul_le_mul_of_nonneg_right hPL.le (norm_nonneg _))
  have hutime : ∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t| := by
    intro x s t hs ht
    by_cases hsp : 0 < s
    · by_cases htp : 0 < t
      · simpa [u, hsp, htp] using hvtime x s t hsp htp
      · have htz : t = 0 := le_antisymm (le_of_not_gt htp) ht
        subst t
        rw [htrace, sub_zero, abs_of_nonneg hs]
        exact hubar x s hs
    · have hsz : s = 0 := le_antisymm (le_of_not_gt hsp) hs
      subst s
      rw [htrace, abs_sub_comm (g x), zero_sub, abs_neg, abs_of_nonneg ht]
      exact hubar x t ht
  have hulip := spaceTime_lipschitz hL hA huspace hutime
  have hucont : ContinuousOn u D :=
    hulip.continuousOn.mono (fun z hz => show 0 ≤ z.2 from (show 0 < z.2 from hz.2).le)
  have he : Set.EqOn v u D := by
    intro z hz
    have ht : 0 < z.2 := hz.2
    simp [u, ht]
  have hvcont : ContinuousOn v D := hucont.congr he
  have hloweq : Set.EqOn (lowerEnvelope D v) u D := by
    intro z hz
    letI : NeBot (𝓝[D] z) := nhdsWithin_neBot_of_mem hz
    unfold lowerEnvelope
    rw [(hvcont z hz).tendsto.liminf_eq]
    exact he hz
  have hsol : IsViscositySolution H D u :=
    ⟨hucont, subsolution_congr hvc.1 he, supersolution_congr hvl hloweq⟩
  refine ⟨u, ⟨hsol, htrace, ?_⟩, hubar, huspace, hutime⟩
  intro T hT
  exact hulip.uniformContinuousOn.mono (fun z hz => hz.2.1)

end FiniteRange.HJ
