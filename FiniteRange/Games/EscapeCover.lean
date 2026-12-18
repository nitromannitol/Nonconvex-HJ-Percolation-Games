import FiniteRange.Games.PairSymbol
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Lattice

/-! S5: compactness of the unit sphere turns an individual positive
cone loss at each zero of the homogeneous symbol into a uniform
large-tilt alternative. -/

open Set

namespace FiniteRange.Games

noncomputable section

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable [Fintype A] [Nonempty A]

theorem continuous_finiteMax_functions (f : A → E → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun x => finiteMax (fun a => f a x)) := by
  classical
  have h (x : E) : finiteMax (fun a => f a x) = Finset.univ.sup' Finset.univ_nonempty (fun a => f a x) := by
    apply le_antisymm
    · exact Finset.le_sup' (f := fun a => f a x) (Finset.mem_univ (argmax (fun a => f a x)))
    · exact Finset.sup'_le _ _ (fun a _ => le_finiteMax (fun a => f a x) a)
  simp_rw [h]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty (fun a _ => hf a)

/-- Compactness supplies one positive minimum of the maximum of the
absolute symbol and the available directional losses on the sphere. -/
theorem compact_escape_cover (σ : E → ℝ) (loss : A → E → ℝ)
    (hs : Continuous σ) (hl : ∀ a, Continuous (loss a))
    (hσ : ∀ p (t : ℝ), 0≤t → σ (t • p)=t*σ p)
    (hhom : ∀ a p (t : ℝ), 0≤t → loss a (t • p)=t*loss a p)
    (hzero : ∀ p, ‖p‖=1 → σ p=0 → ∃ a, 0<loss a p)
    (K L : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ p, R≤‖p‖ → |σ p|≤K → ∃ a, L≤loss a p := by
  let sphere := {p : E | ‖p‖=1}
  have hcompact : IsCompact sphere := by
    change IsCompact {p : E | ‖p‖=1}
    simpa [Metric.sphere,dist_zero_right] using isCompact_sphere (0:E) (1:ℝ)
  let F := fun p => max |σ p| (finiteMax (fun a => loss a p))
  have hcont : Continuous F := hs.abs.max (continuous_finiteMax_functions loss hl)
  by_cases hn : sphere.Nonempty
  · obtain ⟨p₀,hp₀,hmin⟩ := hcompact.exists_isMinOn hn hcont.continuousOn
    have hpos : 0<F p₀ := by
      by_cases hz : σ p₀=0
      · obtain ⟨a,ha⟩ := hzero p₀ hp₀ hz
        exact ha.trans_le ((le_finiteMax (fun a => loss a p₀) a).trans (le_max_right _ _))
      · exact (abs_pos.mpr hz).trans_le (le_max_left _ _)
    let R := (max (max K L) 0+1)/F p₀
    refine ⟨R,by dsimp [R]; positivity,?_⟩
    intro p hp hK
    have hp' : 0<‖p‖ := (show 0<R by dsimp [R]; positivity).trans_le hp
    let u := ‖p‖⁻¹ • p
    have hu : u∈sphere := by
      change ‖‖p‖⁻¹ • p‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp'.le),inv_mul_cancel₀ hp'.ne']
    have hup : ‖p‖ • u=p := by dsimp [u]; rw [smul_smul,mul_inv_cancel₀ hp'.ne',one_smul]
    have hFhom : F p=‖p‖*F u := by
      nth_rw 1 [← hup]
      unfold F
      rw [hσ u _ hp'.le,abs_mul,abs_of_nonneg hp'.le]
      have he : (fun a => loss a (‖p‖ • u))=(fun a => ‖p‖*loss a u+0) := by
        funext a; rw [hhom a u _ hp'.le,add_zero]
      rw [he,finiteMax_affine _ _ hp'.le,add_zero,← mul_max_of_nonneg _ _ hp'.le]
    have hmin' : F p₀≤F u := hmin hu
    have hR : max (max K L) 0+1≤F p := by
      rw [hFhom]
      have h := (div_le_iff₀ hpos).mp hp
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hmin' hp'.le])
    refine ⟨argmax (fun a => loss a p),?_⟩
    change L≤finiteMax (fun a => loss a p)
    have hk' : K<max (max K L) 0+1 := by have := le_max_left K L; have := le_max_left (max K L) 0; linarith
    have hl' : L<max (max K L) 0+1 := by have := le_max_right K L; have := le_max_left (max K L) 0; linarith
    by_contra! hbad
    have hlt : F p<max (max K L) 0+1 := max_lt (hK.trans_lt hk') (hbad.trans hl')
    linarith
  · refine ⟨1,zero_lt_one,?_⟩
    intro p hp hK
    have hp' : 0<‖p‖ := zero_lt_one.trans_le hp
    have hu : ‖p‖⁻¹ • p∈sphere := by
      change ‖‖p‖⁻¹ • p‖=1
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp'.le),inv_mul_cancel₀ hp'.ne']
    exact (hn ⟨_,hu⟩).elim

end
end FiniteRange.Games
