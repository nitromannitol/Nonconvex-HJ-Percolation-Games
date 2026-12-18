import FiniteRange.Games.Assembly.BoundaryScale
import FiniteRange.Games.Assembly.DyadicLength

/-! H9. After choosing the mesh and the inner radius, all remaining
bounds hold uniformly for every admissible observation radius. -/
open Filter Set Real
namespace FiniteRange.Games.TailKind
noncomputable section

theorem radius_large (r : TailKind) {ν w : ℝ} (hu : ν < 1) (hw : 0 < w)
    {P : ℝ → Prop} (hp : ∀ᶠ u : ℝ in atTop, P u) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, N*exp (-r.length ν N) ≤ R → P (R/w^2) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp hp
  filter_upwards [(ring_min_top (r.length_le hu)).eventually
    (eventually_ge_atTop (t*w^2))] with N hn R hR
  exact ht _ ((le_div_iff₀ (by positivity)).mpr (hn.trans hR))

theorem outer_fit (r : TailKind) {ν w τ a : ℝ} (hν : 0 < ν)
    (hw : 0 < w) (ha : 0 < a) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, N*exp (-r.length ν N) ≤ R →
      r.start ν N ≤ τ*(a*(R/w))/2 ∧ ∀ l, a*(R/w) ≤ l →
        4*N*exp (r.length ν N/2)+l ≤ exp (3*r.length ν N)*(τ*l/2) := by
  have ht := r.length_top hν
  have he := tendsto_exp_atTop.comp ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 0),
    he.eventually (eventually_ge_atTop (2*w/(τ*a))),
    he.eventually (eventually_ge_atTop (4*4*w/(τ*a))),
    he.eventually (eventually_ge_atTop (4/τ))] with N hN hL h₁ h₂ h₃ R hR
  refine boundary_outer_window (by positivity : 0 < (N:ℝ)) hL hw ha hτ
    (by norm_num : (0:ℝ) ≤ 4) hR le_rfl ?_ ?_ ?_
  · rw [mul_comm (τ*a)]
    exact (div_le_iff₀ (by positivity)).mp h₁
  · rw [mul_comm (τ*a)]
    exact (div_le_iff₀ (by positivity)).mp
      (h₂.trans (exp_le_exp.mpr (by linarith only [hL])))
  · rw [mul_comm τ]
    exact (div_le_iff₀ hτ).mp (h₃.trans (exp_le_exp.mpr (by linarith only [hL])))

theorem trial_center {N R w L D x y : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hR : 0 ≤ R) (hw : 2 ≤ w) (hsize : 2*(16*D) ≤ w^2)
    (hR' : R ≤ N*exp (-L/2)) (hy : y ≤ 2*(N*exp (L/2)))
    (hx : x ≤ 16*D*(R/w^2)+y) : x+R/w ≤ 4*N*exp (L/2) := by
  have hw' : 0 < w := by linarith only [hw]
  have h₁ := mul_le_mul_of_nonneg_right hsize (div_nonneg hR (sq_nonneg w))
  rw [show w^2*(R/w^2)=R by field_simp] at h₁
  have h₂ := hR'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -L/2 ≤ L/2 by linarith only [hL])) hN)
  have h₃ := div_le_self hR (show 1 ≤ w by linarith only [hw])
  linarith only [hx,hy,h₁,h₂,h₃,hR]

end
end FiniteRange.Games.TailKind
