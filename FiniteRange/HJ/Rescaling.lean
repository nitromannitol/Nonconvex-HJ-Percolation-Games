import FiniteRange.HJ.Affine
import FiniteRange.HJ.Viscosity

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Scaling of the evolution and initial datum for the fast-variable equation. -/
def rescaledEvolution (S : Evolution d) (ε : ℝ) : Evolution d :=
  fun t g x => ε * S (t / ε) (fun y => g (ε • y) / ε) (ε⁻¹ • x)

theorem plane_smul (p x : Space d) (a : ℝ) :
    plane p (a • x) = a * plane p x := by
  simp [plane, real_inner_smul_right]

/-- The precise affine rescaling identity used in the proof of H1. -/
theorem rescaledEvolution_plane (S : Evolution d) {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (p x : Space d) :
    rescaledEvolution S ε t (plane p) x =
      plane p x - t * affineDecrease S (t / ε) (ε⁻¹ • x) p := by
  have hg : (fun y => plane p (ε • y) / ε) = plane p := by
    funext y
    rw [plane_smul]
    field_simp
  unfold rescaledEvolution
  rw [hg, ← recover_plane_evolution S (div_pos ht hε) (ε⁻¹ • x) p, plane_smul]
  field_simp

theorem rescaledEvolution_zero {S : Evolution d} (hsemi : IsEvolutionSemigroup S)
    {ε : ℝ} (hε : 0 < ε) (p x : Space d) :
    rescaledEvolution S ε 0 (plane p) x = plane p x := by
  have hg : (fun y => plane p (ε • y) / ε) = plane p := by
    funext y
    rw [plane_smul]
    field_simp
  have hu := spatialLipschitz_uniformContinuous (norm_nonneg p) (plane_lipschitz (p := p) le_rfl)
  unfold rescaledEvolution
  rw [hg, zero_div, hsemi.1 _ hu, plane_smul]
  field_simp

/-- The common affine convergence property on proportional spatial balls. -/
def UniformAffineConvergence (S : Evolution d) (barH : Space d → ℝ) : Prop :=
  ∀ P J η : ℝ, 0 ≤ P → 0 ≤ J → 0 < η →
    ∃ t₀ : ℝ, ∀ t ≥ t₀, 0 < t → ∀ x p : Space d,
      ‖x‖ ≤ J * t → ‖p‖ ≤ P → |affineDecrease S t x p - barH p| ≤ η

/-- Uniform affine convergence implies convergence of every rescaled plane
on compact space-time boxes including time zero. The bounded-decrease
estimate is the affine barrier consequence from D8. -/
theorem rescaled_planes_uniform {S : Evolution d} {barH : Space d → ℝ}
    (hsemi : IsEvolutionSemigroup S) (hconv : UniformAffineConvergence S barH)
    (hbound : ∀ p : Space d, ∃ A : ℝ, 0 ≤ A ∧
      ∀ t > 0, ∀ x, |affineDecrease S t x p| ≤ A)
    (p : Space d) {R T η : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ (x : Space d) (t : ℝ),
      ‖x‖ ≤ R → 0 ≤ t → t ≤ T →
      |rescaledEvolution S ε t (plane p) x - (plane p x - t * barH p)| ≤ η := by
  obtain ⟨A, hA, hb⟩ := hbound p
  let δ := η / (A + |barH p| + 1)
  have hden : 0 < A + |barH p| + 1 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  let κ := η / (T + 1)
  have hκ : 0 < κ := div_pos hη (by positivity)
  obtain ⟨t₀, ht₀⟩ := hconv ‖p‖ (R / δ) κ (norm_nonneg p) (div_nonneg hR hδ.le) hκ
  let ε₀ := δ / max t₀ 1
  have hm : 0 < max t₀ 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨ε₀, div_pos hδ hm, ?_⟩
  intro ε hε he x t hx ht htT
  by_cases ht0 : t = 0
  · subst t
    rw [rescaledEvolution_zero hsemi hε]
    simpa using hη.le
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [rescaledEvolution_plane S hε htpos]
  rw [show plane p x - t * affineDecrease S (t / ε) (ε⁻¹ • x) p -
      (plane p x - t * barH p) =
        -(t * (affineDecrease S (t / ε) (ε⁻¹ • x) p - barH p)) by ring,
    abs_neg, abs_mul, abs_of_nonneg ht]
  by_cases hsmall : t ≤ δ
  · have hs := hb (t / ε) (div_pos htpos hε) (ε⁻¹ • x)
    have hbd : |affineDecrease S (t / ε) (ε⁻¹ • x) p - barH p| ≤ A + |barH p| :=
      (abs_sub _ _).trans (add_le_add hs le_rfl)
    calc
      _ ≤ t * (A + |barH p|) := mul_le_mul_of_nonneg_left hbd ht
      _ ≤ δ * (A + |barH p|) :=
        mul_le_mul_of_nonneg_right hsmall (add_nonneg hA (abs_nonneg _))
      _ ≤ δ * (A + |barH p| + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = η := by dsimp [δ]; field_simp
  · have htδ : δ ≤ t := le_of_not_ge hsmall
    have hscale : t₀ ≤ t / ε := by
      apply (le_div_iff₀ hε).mpr
      have hε' : ε * max t₀ 1 ≤ δ := (le_div_iff₀ hm).mp he
      calc
        t₀ * ε ≤ max t₀ 1 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
        _ = ε * max t₀ 1 := mul_comm _ _
        _ ≤ δ := hε'
        _ ≤ t := htδ
    have hx' : ‖ε⁻¹ • x‖ ≤ (R / δ) * (t / ε) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
      calc
        _ ≤ ε⁻¹ * R := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hε.le)
        _ = (R / δ) * (δ / ε) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htδ hε.le)
          (div_nonneg hR hδ.le)
    have hbd := ht₀ (t / ε) hscale (div_pos htpos hε) (ε⁻¹ • x) p hx' le_rfl
    calc
      _ ≤ t * κ := mul_le_mul_of_nonneg_left hbd ht
      _ ≤ T * κ := mul_le_mul_of_nonneg_right htT hκ.le
      _ ≤ (T + 1) * κ := mul_le_mul_of_nonneg_right (by linarith) hκ.le
      _ = η := by dsimp [κ]; field_simp

end FiniteRange.HJ
