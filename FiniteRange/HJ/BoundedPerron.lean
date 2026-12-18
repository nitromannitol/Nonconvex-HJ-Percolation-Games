import FiniteRange.HJ.CauchyComparison

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- Time tilt transfers a subsolution between globally close
Hamiltonians, without any bound on the test momentum. -/
theorem subsolution_shift_hamiltonian_global {H K : Hamiltonian d} {u : SpaceTime d → ℝ}
    (hu : IsSubsolution H (positiveTime d) u) {e : ℝ}
    (hHK : ∀ x p, K p x-H p x ≤ e) :
    IsSubsolution K (positiveTime d) (fun z => u z-e*z.2) := by
  have hc : Continuous (fun z : SpaceTime d => -(e*z.2)) :=
    (continuous_const.mul continuous_snd).neg
  have hsem := hu.1.add hc.continuousOn.upperSemicontinuousOn
  change UpperSemicontinuousOn (fun z => u z + -(e*z.2)) (positiveTime d) at hsem
  refine ⟨by simpa only [sub_eq_add_neg] using hsem, ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ y+e*y.2
  have ht : HasFDerivAt (fun y : SpaceTime d => e*y.2) (jet 0 e) z := by
    have h' := (hasFDerivAt_snd :
      HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ (Space d) ℝ) z).const_mul e
    apply h'.congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    simp [jet_apply, plane]
  have hdψ := hd.add ht
  rw [jet_add,add_zero] at hdψ
  have hmψ : IsLocalMaxOn (fun y => u y-ψ y) (positiveTime d) z := by
    rw [show (fun y => u y-ψ y) = (fun y => u y-e*y.2-φ y) by funext y; dsimp [ψ]; ring]
    exact hm
  have hi := hu.2 z hz ψ (hφ.add (contDiffAt_const.mul contDiffAt_snd)) p (r+e) hdψ hmψ
  linarith [hHK z.1 p]

/-- D2 for globally bounded Hamiltonians: the maximal Perron
subsolution inherits an explicit spatial modulus on each time strip
by translating it and subtracting the Hamiltonian error. -/
theorem perron_spatial_modulus {H : Hamiltonian d} {g : Space d → ℝ} {A P : ℝ}
    (_hP : 0 ≤ P) (hA : 0 ≤ A) (hg : SpatialLipschitz P g)
    (θ : Modulus) (hmod : ∀ x y p, |H p x-H p y| ≤ θ ‖x-y‖)
    (hsub : IsSubsolution H (positiveTime d) (fun z => g z.1-A*z.2))
    {u : SpaceTime d → ℝ}
    (hu : PerronCandidate H (positiveTime d)
      (fun z => g z.1-A*z.2) (fun z => g z.1+A*z.2) u)
    (hmax : ∀ v, PerronCandidate H (positiveTime d)
      (fun z => g z.1-A*z.2) (fun z => g z.1+A*z.2) v →
      ∀ z ∈ positiveTime d, v z ≤ u z) :
    ∀ x y t, 0 < t → |u (x,t)-u (y,t)| ≤ P*‖x-y‖+t*θ ‖x-y‖ := by
  have hone : ∀ x a t, 0 < t →
      u (x+a,t)-u (x,t) ≤ P*‖a‖+t*θ ‖a‖ := by
    intro x a t ht
    let e := θ ‖a‖
    have he : 0 ≤ e := θ.nonneg _ (norm_nonneg _)
    let v : SpaceTime d → ℝ := fun z => u (z.1+a,z.2)+(-P*‖a‖)-e*z.2
    have hvs : IsSubsolution H (positiveTime d) v :=
      subsolution_shift_hamiltonian_global (subsolution_space_translate hu.1 a (-P*‖a‖))
        (fun x p => by
          have h := (abs_le.mp (hmod x (x+a) p)).2
          simpa [translatedHamiltonian,e,show x-(x+a) = -a by abel] using h)
    let lo : SpaceTime d → ℝ := fun z => g z.1-A*z.2
    let w : SpaceTime d → ℝ := fun z => max (lo z) (v z)
    have hw : PerronCandidate H (positiveTime d) lo (fun z => g z.1+A*z.2) w := by
      refine ⟨subsolution_max hsub hvs,?_⟩
      intro z hz
      refine ⟨le_max_left _ _,max_le ?_ ?_⟩
      · change g z.1-A*z.2 ≤ g z.1+A*z.2
        nlinarith [mul_nonneg hA hz.2.le]
      · have h := (hu.2 (z.1+a,z.2) ⟨Set.mem_univ _,hz.2⟩).2
        change u (z.1+a,z.2) ≤ g (z.1+a)+A*z.2 at h
        have h' := (abs_le.mp (hg (z.1+a) z.1)).2
        rw [add_sub_cancel_left] at h'
        change u (z.1+a,z.2)+(-P*‖a‖)-e*z.2 ≤ g z.1+A*z.2
        linarith [mul_nonneg he hz.2.le]
    have h := (le_max_right (lo (x,t)) (v (x,t))).trans (hmax w hw (x,t) ⟨Set.mem_univ _,ht⟩)
    change u (x+a,t)+(-P*‖a‖)-e*t ≤ u (x,t) at h
    dsimp [e] at h
    linarith
  intro x y t ht
  have hxy := hone y (x-y) t ht
  rw [show y+(x-y)=x by abel] at hxy
  have hyx := hone x (y-x) t ht
  rw [show x+(y-x)=y by abel,norm_sub_rev y x] at hyx
  exact abs_le.mpr ⟨by linarith, hxy⟩

theorem bounded_cauchy_solution (X1 : PerronX1 d) (H : Hamiltonian d)
    (hH : Continuous (Function.uncurry H)) {g : Space d → ℝ} {P A : ℝ}
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hg : SpatialLipschitz P g)
    (hbound : ∀ p x, |H p x| ≤ A)
    (θ : Modulus) (hmod : ∀ x y p, |H p x-H p y| ≤ θ ‖x-y‖) :
    ∃ u : SpaceTime d → ℝ, IsCauchySolution H g u ∧
      (∀ x t, 0 ≤ t → |u (x,t)-g x| ≤ A*t) ∧
      (∀ x y t, 0 ≤ t → |u (x,t)-u (y,t)| ≤ P*‖x-y‖+t*θ ‖x-y‖) ∧
      (∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t|) := by
  let D := positiveTime d
  let lo : SpaceTime d → ℝ := fun z => g z.1-A*z.2
  let hi : SpaceTime d → ℝ := fun z => g z.1+A*z.2
  let v := perronEnvelope H D lo hi
  have hD : IsOpen D := isOpen_univ.prod isOpen_Ioi
  have hgc := (spatialLipschitz_uniformContinuous hP hg).continuous
  have hlo : Continuous lo := by unfold lo; fun_prop
  have hhi : Continuous hi := by unfold hi; fun_prop
  have hsub : IsSubsolution H D lo :=
    time_lower_barrier hD hP hg (fun p x _ => (abs_le.mp (hbound p x)).2)
  have hsup : IsSupersolution H D hi :=
    time_upper_barrier hD hP hg (fun p x _ => (abs_le.mp (hbound p x)).1)
  have hord : ∀ z ∈ D, lo z ≤ hi z := by
    intro z hz
    dsimp [lo,hi]
    nlinarith [mul_nonneg hA hz.2.le]
  obtain ⟨hvc,hvl⟩ := perron_maximal_subsolution X1 hD hH hlo.continuousOn
    hhi.continuousOn hsub hsup hord
  change PerronCandidate H D lo hi v at hvc
  change IsSupersolution H D (lowerEnvelope D v) at hvl
  have hmax : ∀ w, PerronCandidate H D lo hi w → ∀ z ∈ D, w z ≤ v z :=
    fun _ hw z hz => le_perronEnvelope hw hz
  have hvtime : ∀ x s t, 0 < s → 0 < t → |v (x,s)-v (x,t)| ≤ A*|s-t| :=
    fun x s t hs ht => perron_time_lipschitz hA hgc hsub hvc hmax x hs ht
  have hvbar : ∀ x t, 0 < t → g x-A*t ≤ v (x,t) ∧ v (x,t) ≤ g x+A*t :=
    fun x t ht => hvc.2 (x,t) ⟨Set.mem_univ _,ht⟩
  have hvspace := perron_spatial_modulus hP hA hg θ hmod hsub hvc hmax
  let u : SpaceTime d → ℝ := fun z => if 0 < z.2 then v z else g z.1
  have htrace : ∀ x, u (x,0) = g x := by intro x; simp [u]
  have hubar : ∀ x t, 0 ≤ t → |u (x,t)-g x| ≤ A*t := by
    intro x t ht
    by_cases htp : 0 < t
    · have h := hvbar x t htp
      change |(if 0 < t then v (x,t) else g x)-g x| ≤ A*t
      rw [if_pos htp]
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
    · have htz : t=0 := le_antisymm (le_of_not_gt htp) ht
      subst t
      simp [u]
  have huspace : ∀ x y t, 0 ≤ t → |u (x,t)-u (y,t)| ≤ P*‖x-y‖+t*θ ‖x-y‖ := by
    intro x y t ht
    by_cases htp : 0 < t
    · simpa [u,htp] using hvspace x y t htp
    · have htz : t=0 := le_antisymm (le_of_not_gt htp) ht
      subst t
      simpa [u] using hg x y
  have hutime : ∀ x s t, 0 ≤ s → 0 ≤ t → |u (x,s)-u (x,t)| ≤ A*|s-t| := by
    intro x s t hs ht
    by_cases hsp : 0 < s
    · by_cases htp : 0 < t
      · simpa [u,hsp,htp] using hvtime x s t hsp htp
      · have htz : t=0 := le_antisymm (le_of_not_gt htp) ht
        subst t
        rw [htrace,sub_zero,abs_of_nonneg hs]
        exact hubar x s hs
    · have hsz : s=0 := le_antisymm (le_of_not_gt hsp) hs
      subst s
      rw [htrace,abs_sub_comm (g x),zero_sub,abs_neg,abs_of_nonneg ht]
      exact hubar x t ht
  have huc : ∀ T ≥ 0, UniformContinuousOn u (closedStrip d T) := by
    intro T hT
    apply Metric.uniformContinuousOn_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hθ⟩ := Metric.continuousAt_iff.mp θ.continuousAtZero
      (ε/(3*(T+1))) (by positivity)
    let r := min δ (ε/(3*(P+A+1)))
    have hr : 0 < r := lt_min hδ (by positivity)
    refine ⟨r,hr,?_⟩
    intro z hz w hw hd
    have hdistx : ‖z.1-w.1‖ < r := by
      rw [← dist_eq_norm]
      exact (le_max_left _ _).trans_lt hd
    have hdistt : |z.2-w.2| < r := by
      rw [← Real.dist_eq]
      exact (le_max_right _ _).trans_lt hd
    have hθ' := hθ (show dist ‖z.1-w.1‖ 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
      exact hdistx.trans_le (min_le_left _ _))
    rw [θ.atZero,Real.dist_eq,sub_zero,abs_of_nonneg (θ.nonneg _ (norm_nonneg _))] at hθ'
    have hsplit : |u z-u w| ≤
        P*‖z.1-w.1‖+z.2*θ ‖z.1-w.1‖+A*|z.2-w.2| :=
      (abs_sub_le (u z) (u (w.1,z.2)) (u w)).trans
        (add_le_add (huspace z.1 w.1 z.2 hz.2.1) (hutime w.1 z.2 w.2 hz.2.1 hw.2.1))
    rw [Real.dist_eq]
    have hθ'' : z.2*θ ‖z.1-w.1‖ ≤ ε/3 := by
      have hh := mul_le_mul hz.2.2 hθ'.le (θ.nonneg _ (norm_nonneg _)) hT
      calc
        _ ≤ T*(ε/(3*(T+1))) := hh
        _ ≤ ε/3 := by
          rw [← mul_div_assoc,div_le_iff₀ (show 0 < 3*(T+1) by positivity)]
          nlinarith
    have hlin : P*‖z.1-w.1‖+A*|z.2-w.2| ≤ ε/3 := by
      have hb := min_le_right δ (ε/(3*(P+A+1)))
      have hx := mul_le_mul_of_nonneg_left (hdistx.le.trans hb) hP
      have ht := mul_le_mul_of_nonneg_left (hdistt.le.trans hb) hA
      calc
        _ ≤ (P+A)*(ε/(3*(P+A+1))) := by linarith
        _ ≤ ε/3 := by
          rw [← mul_div_assoc,div_le_iff₀ (show 0 < 3*(P+A+1) by positivity)]
          nlinarith
    linarith
  have hucont : ContinuousOn u D := by
    intro z hz
    let T := z.2+1
    have ht : 0 < z.2 := hz.2
    have hmem : z ∈ openStrip d T := ⟨Set.mem_univ _,ht,by dsimp [T]; linarith⟩
    have hs : closedStrip d T ∈ 𝓝 z :=
      Filter.mem_of_superset ((isOpen_openStrip d T).mem_nhds hmem)
        (fun y hy => ⟨Set.mem_univ _,hy.2.1.le,hy.2.2.le⟩)
    exact (((huc T (by dsimp [T]; linarith)).continuousOn z (mem_of_mem_nhds hs)).continuousAt hs).continuousWithinAt
  have he : Set.EqOn v u D := by
    intro z hz
    have ht : 0 < z.2 := hz.2
    simp [u,ht]
  have hvcont : ContinuousOn v D := hucont.congr he
  have hloweq : Set.EqOn (lowerEnvelope D v) u D := by
    intro z hz
    letI : NeBot (𝓝[D] z) := nhdsWithin_neBot_of_mem hz
    unfold lowerEnvelope
    rw [(hvcont z hz).tendsto.liminf_eq]
    exact he hz
  exact ⟨u,⟨⟨hucont,subsolution_congr hvc.1 he,supersolution_congr hvl hloweq⟩,htrace,huc⟩,
    hubar,huspace,hutime⟩

end FiniteRange.HJ
