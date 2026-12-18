import FiniteRange.HJ.AutonomousShift
import FiniteRange.HJ.StripComparison

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

/-- Reflection of the Hamiltonian in G0. -/
def reflectedHamiltonian (H : Hamiltonian d) : Hamiltonian d :=
  fun p x => -H (-p) x

theorem reflected_subsolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hu : IsSupersolution H D u) :
    IsSubsolution (reflectedHamiltonian H) D (fun z => -u z) := by
  refine ⟨hu.1.neg, ?_⟩
  intro z hz φ hφ p r hd hm
  have hψ := hd.neg
  rw [jet_neg] at hψ
  have hmin : IsLocalMinOn (fun y => u y-(-φ y)) D z := by
    have he : (fun y => u y-(-φ y)) = fun y => -((-u y)-φ y) := by
      funext y
      ring
    rw [he]
    exact hm.neg
  have hi := hu.2 z hz (fun y => -φ y) hφ.neg (-p) (-r) hψ hmin
  change r-H (-p) z.1 ≤ 0
  linarith

theorem reflected_supersolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hu : IsSubsolution H D u) :
    IsSupersolution (reflectedHamiltonian H) D (fun z => -u z) := by
  refine ⟨hu.1.neg, ?_⟩
  intro z hz φ hφ p r hd hm
  have hψ := hd.neg
  rw [jet_neg] at hψ
  have hmax : IsLocalMaxOn (fun y => u y-(-φ y)) D z := by
    have he : (fun y => u y-(-φ y)) = fun y => -((-u y)-φ y) := by
      funext y
      ring
    rw [he]
    exact hm.neg
  have hi := hu.2 z hz (fun y => -φ y) hφ.neg (-p) (-r) hψ hmax
  change 0 ≤ r-H (-p) z.1
  linarith

def reflectedEvolution (S : Evolution d) : Evolution d :=
  fun t g x => -S t (fun y => -g y) x

/-- Reflection sends the actual Cauchy solution operator to one for the
reflected equation, including its trace and uniform strip continuity. -/
theorem reflectedEvolution_solves {H : Hamiltonian d} {S : Evolution d}
    (hS : SolvesCauchy H S) :
    SolvesCauchy (reflectedHamiltonian H) (reflectedEvolution S) := by
  intro g hg
  obtain ⟨⟨hc, hsub, hsup⟩, htrace, huc⟩ := hS (fun y => -g y) hg.neg
  refine ⟨⟨hc.neg, reflected_subsolution hsup, reflected_supersolution hsub⟩, ?_, ?_⟩
  · intro x
    change -S 0 (fun y => -g y) x = g x
    have h : S 0 (fun y => -g y) x = -g x := htrace x
    rw [h, neg_neg]
  · intro T hT
    exact uniformContinuous_neg.comp_uniformContinuousOn (huc T hT)

theorem reflected_affineDecrease (S : Evolution d) (t : ℝ) (x p : Space d) :
    affineDecrease (reflectedEvolution S) t x p = -affineDecrease S t x (-p) := by
  have he : (fun y => -plane p y) = plane (-p) := by
    funext y
    simp [plane]
  unfold affineDecrease decrease reflectedEvolution
  rw [he]
  simp [plane]
  ring

/-- Translate the spatial variable of the Hamiltonian. -/
def translatedHamiltonian (H : Hamiltonian d) (a : Space d) : Hamiltonian d :=
  fun p x => H p (x+a)

/-- Spatial translation, with an arbitrary additive constant, preserves
every upper viscosity test for the translated Hamiltonian. -/
theorem subsolution_space_translate {H : Hamiltonian d} {u : SpaceTime d → ℝ}
    (hu : IsSubsolution H (positiveTime d) u) (a : Space d) (c : ℝ) :
    IsSubsolution (translatedHamiltonian H a) (positiveTime d)
      (fun z => u (z.1+a,z.2)+c) := by
  let A : SpaceTime d := (a,0)
  let f : SpaceTime d → SpaceTime d := fun z => z+A
  let k : SpaceTime d → SpaceTime d := fun z => z-A
  have hD : IsOpen (positiveTime d) := isOpen_univ.prod isOpen_Ioi
  have hf : Continuous f := continuous_id.add continuous_const
  have hk : Continuous k := continuous_id.sub continuous_const
  have hfeq : ∀ z : SpaceTime d, f z = (z.1+a,z.2) := by
    intro z
    apply Prod.ext <;> simp [f,A]
  have hmap : MapsTo f (positiveTime d) (positiveTime d) := by
    intro z hz
    rw [hfeq]
    exact ⟨Set.mem_univ _,hz.2⟩
  have he : (fun z : SpaceTime d => u (z.1+a,z.2)+c) = fun z => u (f z)+c := by
    funext z
    rw [hfeq]
  rw [he]
  refine ⟨(hu.1.comp hf.continuousOn hmap).add (upperSemicontinuousOn_const (z := c)), ?_⟩
  intro z hz φ hφ p r hd hm
  let ψ : SpaceTime d → ℝ := fun y => φ (k y)-c
  have hkf : k (f z) = z := by simp [k,f]
  have hkd : HasFDerivAt k (ContinuousLinearMap.id ℝ (SpaceTime d)) (f z) :=
    (hasFDerivAt_id (f z)).sub_const A
  have hks : ContDiffAt ℝ 1 k (f z) := by unfold k; fun_prop
  have hψs : ContDiffAt ℝ 1 ψ (f z) := by
    have hφ' : ContDiffAt ℝ 1 φ (k (f z)) := by rwa [hkf]
    exact (hφ'.comp (f z) hks).sub contDiffAt_const
  have hψd : HasFDerivAt ψ (jet p r) (f z) := by
    have hd' : HasFDerivAt φ (jet p r) (k (f z)) := by rwa [hkf]
    simpa [ψ,Function.comp_def] using (hd'.comp (f z) hkd).sub_const c
  have hl := hm.isLocalMax (hD.mem_nhds hz)
  rw [← hkf] at hl
  have hl' := hl.comp_continuous hk.continuousAt
  change IsLocalMax (fun y => u (f (k y))+c-φ (k y)) (f z) at hl'
  have he' : (fun y => u (f (k y))+c-φ (k y)) = fun y => u y-ψ y := by
    funext y
    have hy : f (k y) = y := by simp [f,k]
    rw [hy]
    dsimp [ψ]
    ring
  rw [he'] at hl'
  have hh := hu.2 (f z) (hmap hz) ψ hψs p r hψd (hl'.on _)
  simpa [hfeq,translatedHamiltonian] using hh

/-- Lower tests transform by the same translation. Use the reflection
identity to reduce to the upper-test result. -/
theorem supersolution_space_translate {H : Hamiltonian d} {u : SpaceTime d → ℝ}
    (hu : IsSupersolution H (positiveTime d) u) (a : Space d) (c : ℝ) :
    IsSupersolution (translatedHamiltonian H a) (positiveTime d)
      (fun z => u (z.1+a,z.2)+c) := by
  have hh := reflected_supersolution (subsolution_space_translate (reflected_subsolution hu) a (-c))
  have hH : reflectedHamiltonian (translatedHamiltonian (reflectedHamiltonian H) a) =
      translatedHamiltonian H a := by
    funext p x
    simp [reflectedHamiltonian,translatedHamiltonian]
  rw [hH] at hh
  have he : (fun z : SpaceTime d => -((-u (z.1+a,z.2))+(-c))) =
      fun z => u (z.1+a,z.2)+c := by funext z; ring
  rwa [he] at hh

/-- The translated Cauchy evolution acts on the datum translated back.
In particular, affine data are separated from their additive constant. -/
def translatedEvolution (S : Evolution d) (a : Space d) : Evolution d :=
  fun t g x => S t (fun y => g (y-a)) (x+a)

theorem translatedEvolution_solves {H : Hamiltonian d} {S : Evolution d}
    (hS : SolvesCauchy H S) (a : Space d) :
    SolvesCauchy (translatedHamiltonian H a) (translatedEvolution S a) := by
  intro g hg
  have hg' : UniformContinuous (fun y => g (y-a)) :=
    hg.comp (uniformContinuous_id.sub uniformContinuous_const)
  obtain ⟨⟨hc,hsub,hsup⟩,htrace,huc⟩ := hS _ hg'
  let f : SpaceTime d → SpaceTime d := fun z => z+(a,0)
  have hf : UniformContinuous f := uniformContinuous_id.add uniformContinuous_const
  have hf' : ∀ z : SpaceTime d, f z = (z.1+a,z.2) := by
    intro z
    apply Prod.ext <;> simp [f]
  have hm : MapsTo f (positiveTime d) (positiveTime d) := by
    intro z hz
    rw [hf']
    exact ⟨Set.mem_univ _,hz.2⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [translatedEvolution,Function.comp_def,hf'] using hc.comp hf.continuous.continuousOn hm
  · simpa [translatedEvolution] using subsolution_space_translate hsub a 0
  · simpa [translatedEvolution] using supersolution_space_translate hsup a 0
  · intro x
    change S 0 (fun y => g (y-a)) (x+a) = g x
    have ht : S 0 (fun y => g (y-a)) (x+a) = g ((x+a)-a) := htrace (x+a)
    rw [ht,add_sub_cancel_right]
  · intro T hT
    have hmaps : MapsTo f (closedStrip d T) (closedStrip d T) := by
      intro z hz
      rw [hf']
      exact ⟨Set.mem_univ _,hz.2⟩
    simpa [translatedEvolution,Function.comp_def,hf'] using
      (huc T hT).comp hf.uniformContinuousOn hmaps

theorem translated_affineDecrease {S : Evolution d} (hS : AddsConstants S)
    {t : ℝ} (ht : 0 ≤ t) (x p a : Space d) :
    affineDecrease (translatedEvolution S a) t x p = affineDecrease S t (x+a) p := by
  have hu : UniformContinuous (plane p) :=
    spatialLipschitz_uniformContinuous (norm_nonneg p) (plane_lipschitz le_rfl)
  have hg : (fun y => plane p (y-a)) = fun y => plane p y + (-plane p a) := by
    funext y
    rw [← plane_sub,sub_eq_add_neg]
  unfold affineDecrease decrease translatedEvolution
  rw [hg,hS t ht (plane p) hu]
  simp [plane, inner_add_right]
  ring

end FiniteRange.HJ
