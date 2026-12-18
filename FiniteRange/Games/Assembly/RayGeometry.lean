import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Games H4. Short-time and angular tolerances are chosen before the
horizon. All lengths in the observation list are at most C times T. -/
open scoped RealInnerProductSpace
namespace FiniteRange.Games
variable {D w g b C δ T L h : ℝ}

theorem ray_aperture_exists (hw : 0 < w) (hg : 0 < g) (hD : 0 < D)
    (hC : 0 < C) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧
      δ*(D^2+2*C*(4*C+1)) ≤ (w/4)^2 ∧ b*δ*(4*C+3*D+1) ≤ g/2 := by
  obtain ⟨δ,hδ,h⟩ := exists_between (show (0:ℝ) <
    min (1/4) (min ((w/4)^2/(D^2+2*C*(4*C+1))) (g/2/(b*(4*C+3*D+1)))) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  refine ⟨δ,hδ,h₁,(le_div_iff₀ (by positivity)).mp h₃.le,?_⟩
  linarith [(le_div_iff₀ (by positivity)).mp h₄.le]

theorem ray_time_exists {β : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hb : 0 < b)
    (hD : 0 < D) :
    ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ ∀ T h : ℝ, 0 < T → 0 < h → h ≤ τ*T →
      b*D^2*h^2/(2*δ*T) < β*h := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between (show (0:ℝ) < min δ (β*δ/(b*D^2)) by positivity)
  obtain ⟨hlt,hb'⟩ := lt_min_iff.mp hτ'
  refine ⟨τ,hτ,hlt,?_⟩
  intro T h ht hh hsize
  apply (div_lt_iff₀ (by positivity)).mpr
  have h₁ := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hb') (mul_pos hh ht)
  have h₂ := mul_le_mul_of_nonneg_left hsize (show 0 ≤ b*D^2*h by positivity)
  linarith [show 0 < β*δ*h*T by positivity]

theorem ray_alignment_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e z : E} (he : ‖e‖ = 1) (hD : 0 < D) (hw : 0 < w) (hT : 0 < T)
    (_hh : 0 < h) (hδ : 0 < δ) (hδ' : δ < 1) (hstep : h ≤ δ*T)
    (hL : 0 < L) (hfar : ‖z‖ ≤ L) (hnear : L-D*h < ‖z‖) (hmax : L ≤ C*T)
    (hangle : ‖z‖-⟪e,z⟫ ≤ δ*(4*‖z‖+T))
    (hcost : δ*(D^2+2*C*(4*C+1)) ≤ (w/4)^2) :
    ‖z-L • e‖ ≤ w*T/4 := by
  have hsq : ‖z-L • e‖^2 = (L-‖z‖)^2 + 2*L*(‖z‖-⟪e,z⟫) := by
    rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hL.le,he,mul_one,
      real_inner_smul_right,real_inner_comm]
    ring
  have hstep' : L-‖z‖ ≤ D*(δ*T) := by linarith [mul_le_mul_of_nonneg_left hstep hD.le]
  have hrad : (L-‖z‖)^2 ≤ δ*D^2*T^2 := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hfar) hstep' 2).trans ?_
    linarith [mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith)
      (show 0 ≤ D^2*T^2 by positivity)]
  have hangle' : 2*L*(‖z‖-⟪e,z⟫) ≤ 2*(C*T)*(δ*(4*(C*T)+T)) := by
    have hc : 0 < C*T := hL.trans_le hmax
    refine (mul_le_mul_of_nonneg_left hangle (by positivity : 0 ≤ 2*L)).trans ?_
    gcongr; linarith
  have hsq' : ‖z-L • e‖^2 ≤ (w*T/4)^2 := by
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_right hcost (sq_nonneg T)]
  exact le_of_sq_le_sq hsq' (by positivity)

end FiniteRange.Games
