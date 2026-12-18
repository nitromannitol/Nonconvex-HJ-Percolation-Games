import FiniteRange.HJ.Rescaling
import FiniteRange.HJ.Symmetries

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- The PDE rescaling, proved by transforming each C1 test back to the
unscaled equation. -/
theorem scaled_subsolution {H : Hamiltonian d} {u : SpaceTime d → ℝ}
    (hu : IsSubsolution H (positiveTime d) u) {ε : ℝ} (hε : 0 < ε) :
    IsSubsolution (rescaledHamiltonian H ε) (positiveTime d)
      (fun z => ε*u (ε⁻¹ • z)) := by
  let f : SpaceTime d → SpaceTime d := fun z => ε⁻¹ • z
  let k : SpaceTime d → SpaceTime d := fun z => ε • z
  have hf : Continuous f := (uniformContinuous_const_smul ε⁻¹ : UniformContinuous f).continuous
  have hk : Continuous k := (uniformContinuous_const_smul ε : UniformContinuous k).continuous
  have hm : MapsTo f (positiveTime d) (positiveTime d) := by
    intro z hz
    exact ⟨Set.mem_univ _,mul_pos (inv_pos.mpr hε) hz.2⟩
  have hD : IsOpen (positiveTime d) := isOpen_univ.prod isOpen_Ioi
  have hcont : Continuous (fun x : ℝ => ε*x) := continuous_const.mul continuous_id
  have hsemi := hcont.comp_upperSemicontinuousOn (hu.1.comp hf.continuousOn hm)
    (fun _ _ h => mul_le_mul_of_nonneg_left h hε.le)
  refine ⟨hsemi,?_⟩
  intro z hz φ hφ p r hd ht
  let ψ : SpaceTime d → ℝ := fun y => ε⁻¹ * φ (k y)
  have hkf : k (f z) = z := by simp [k,f,smul_smul,hε.ne']
  have hfk : ∀ y : SpaceTime d, f (k y) = y := by
    intro y
    simp [f,k,smul_smul,hε.ne']
  have hkd : HasFDerivAt k (ε • ContinuousLinearMap.id ℝ (SpaceTime d)) (f z) :=
    (hasFDerivAt_id (f z)).const_smul ε
  have hks : ContDiffAt ℝ 1 k (f z) := by unfold k; fun_prop
  have hψs : ContDiffAt ℝ 1 ψ (f z) := by
    have hφ' : ContDiffAt ℝ 1 φ (k (f z)) := by rwa [hkf]
    exact contDiffAt_const.mul (hφ'.comp (f z) hks)
  have hψd : HasFDerivAt ψ (jet p r) (f z) := by
    have hd' : HasFDerivAt φ (jet p r) (k (f z)) := by rwa [hkf]
    apply ((hd'.comp (f z) hkd).const_mul ε⁻¹).congr_fderiv
    apply ContinuousLinearMap.ext
    intro y
    change ε⁻¹ * jet p r (ε • y) = jet p r y
    rw [map_smul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul]
  have hl := ht.isLocalMax (hD.mem_nhds hz)
  rw [← hkf] at hl
  have hl' := hl.comp_continuous hk.continuousAt
  have hmax : IsLocalMax (fun y => u y-ψ y) (f z) := by
    have he : (fun y => ε*u (f (k y))-φ (k y)) =
        fun y => ε*(u y-ψ y) := by
      funext y
      rw [hfk]
      dsimp [ψ]
      field_simp
    change IsLocalMax (fun y => ε*u (f (k y))-φ (k y)) (f z) at hl'
    rw [he] at hl'
    have hh := hl'.comp_mono (show Monotone (fun x : ℝ => ε⁻¹*x) from
      fun _ _ hab => mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hε.le))
    apply hh.congr
    filter_upwards with y
    change ε⁻¹*(ε*(u y-ψ y)) = _
    field_simp
  exact hu.2 (f z) (hm hz) ψ hψs p r hψd (hmax.on _)

theorem scaled_supersolution {H : Hamiltonian d} {u : SpaceTime d → ℝ}
    (hu : IsSupersolution H (positiveTime d) u) {ε : ℝ} (hε : 0 < ε) :
    IsSupersolution (rescaledHamiltonian H ε) (positiveTime d)
      (fun z => ε*u (ε⁻¹ • z)) := by
  have hh := reflected_supersolution (scaled_subsolution (reflected_subsolution hu) hε)
  have heH : reflectedHamiltonian (rescaledHamiltonian (reflectedHamiltonian H) ε) =
      rescaledHamiltonian H ε := by
    funext p x
    simp [rescaledHamiltonian,reflectedHamiltonian]
  rw [heH] at hh
  simpa [mul_neg] using hh

theorem scaledCauchySolution {H : Hamiltonian d} {S : Evolution d}
    (hS : SolvesCauchy H S) {ε : ℝ} (hε : 0 < ε) :
    SolvesCauchy (rescaledHamiltonian H ε) (rescaledEvolution S ε) := by
  intro g hg
  let f : Space d → ℝ := fun y => g (ε • y)/ε
  have hfu : UniformContinuous f := (hg.comp (uniformContinuous_const_smul ε)).div_const' _
  obtain ⟨⟨hc,hsub,hsup⟩,htrace,huc⟩ := hS f hfu
  let u : SpaceTime d → ℝ := fun z => S z.2 f z.1
  let a : SpaceTime d → SpaceTime d := fun z => ε⁻¹ • z
  have ha : UniformContinuous a := uniformContinuous_const_smul ε⁻¹
  have he : (fun z : SpaceTime d => rescaledEvolution S ε z.2 g z.1) =
      fun z => ε*u (a z) := by funext z; simp [rescaledEvolution,u,f,a,div_eq_mul_inv,mul_comm]
  rw [he]
  refine ⟨⟨?_,scaled_subsolution hsub hε,scaled_supersolution hsup hε⟩,?_,?_⟩
  · exact continuousOn_const.mul (hc.comp ha.continuous.continuousOn
      (fun z hz => ⟨Set.mem_univ _,mul_pos (inv_pos.mpr hε) hz.2⟩))
  · intro x
    change ε*S (ε⁻¹*0) f (ε⁻¹ • x)=g x
    rw [mul_zero]
    have hh : S 0 f (ε⁻¹ • x) = f (ε⁻¹ • x) := htrace _
    rw [hh]
    dsimp [f]
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    field_simp
  · intro T hT
    have hm : MapsTo a (closedStrip d T) (closedStrip d (ε⁻¹*T)) := by
      intro z hz
      exact ⟨Set.mem_univ _,mul_nonneg (inv_nonneg.mpr hε.le) hz.2.1,
        mul_le_mul_of_nonneg_left hz.2.2 (inv_nonneg.mpr hε.le)⟩
    exact (Real.uniformContinuous_const_mul (x := ε)).comp_uniformContinuousOn
      ((huc (ε⁻¹*T) (by positivity)).comp ha.uniformContinuousOn hm)

/-- Scaling preserves the spatial Lipschitz constant of the initial data. -/
theorem scaledDatum_lipschitz {g : Space d → ℝ} {P ε : ℝ}
    (hε : 0 < ε) (hg : SpatialLipschitz P g) :
    SpatialLipschitz P (fun y => g (ε • y)/ε) := by
  intro x y
  rw [← sub_div,abs_div,abs_of_pos hε,div_le_iff₀ hε]
  have hh := hg (ε • x) (ε • y)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hε] at hh
  linarith only [hh]

end FiniteRange.HJ
