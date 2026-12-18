import FiniteRange.Shared.ContactThreshold
import Mathlib.Analysis.SpecificLimits.Normed

/-! Order of choices in HJ A9. A fixed mesh is selected before the
number of trials. The tangent offset and short time may depend on both. -/
open Real Filter Topology Metric
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d N : ℕ} {M m π₀ ε C r g δ β : ℝ}

theorem ray_grid (hM : 0 < M) (hm : 0 < m) (hN : 1 ≤ N) {T : ℝ} (ht : 0 < T) :
    ∃ s : Finset (Space d), (s.card : ℝ) ≤
      (10*M*(d+1 : ℝ)/m + 1)^d * (N:ℝ)^d ∧
      ∀ x : Space d, ‖x‖ ≤ 5*(N:ℝ)*M*T → ∃ y ∈ s, ‖x-y‖ ≤ m*T := by
  have hd : 0 < (d+1 : ℝ) := by positivity
  obtain ⟨s,_,hc,hcov⟩ := euclidean_grid (d := d) {x | ‖x‖ ≤ 5*(N:ℝ)*M*T}
    (R := 5*(N:ℝ)*M*T) (by positivity) (div_pos (mul_pos hm ht) hd) (fun _ hx => hx)
  rw [mul_div_cancel₀ _ hd.ne'] at hcov
  refine ⟨s,hc.trans ?_,?_⟩
  · rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [show 2*(5*(N:ℝ)*M*T)/(m*T/(d+1 : ℝ)) = 10*M*(d+1 : ℝ)/m*N by field_simp; ring]
    linarith
  simpa only [dist_eq_norm, Set.mem_setOf_eq] using hcov

theorem ray_count (d : ℕ) (_hM : 0 < M) (_hm : 0 < m) (hp : 0 < π₀)
    (hp' : π₀ ≤ 1) (he : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ (10*M*(d+1 : ℝ)/m + 1)^d * (N:ℝ)^d * (1-π₀)^N ≤ ε := by
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one d (sub_nonneg.mpr hp')
    (sub_lt_self 1 hp)).const_mul ((10*M*(d+1 : ℝ)/m + 1)^d)
  rw [mul_zero] at hh
  obtain ⟨N,hN,h⟩ := ((eventually_ge_atTop 1).and (hh.eventually (gt_mem_nhds he))).exists
  exact ⟨N,hN,by rw [mul_assoc]; exact h.le⟩

theorem ray_mesh (hC : 0 ≤ C) (hg : 0 < g) : ∃ m > 0, C*m < g/8 := by
  have hc : 0 < C+1 := by linarith
  let m := g/8/(C+1)
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m,hm,?_⟩
  linarith [show (C+1)*m = g/8 from mul_div_cancel₀ _ hc.ne']

theorem ray_delta (N : ℕ) (M r : ℝ) (hg : 0 < g) (hm : C*m < g/8) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      (r*δ)*(16*(N:ℝ)*M+3*M+1) ≤ g/8 ∧
      C*(M*δ+sqrt (8*(N:ℝ)*M*δ*(16*(N:ℝ)*M+1))+m) ≤ g/8 := by
  let f := fun δ : ℝ => (r*δ)*(16*(N:ℝ)*M+3*M+1)
  let h := fun δ : ℝ => C*(M*δ+sqrt (8*(N:ℝ)*M*δ*(16*(N:ℝ)*M+1))+m)
  have hf : Continuous f := by unfold f; fun_prop
  have hh : Continuous h := by unfold h; fun_prop
  have h₁ := (hf.tendsto 0).eventually (gt_mem_nhds
    (show f 0 < g/8 by simp [f]; linarith))
  have h₂ := (hh.tendsto 0).eventually (gt_mem_nhds (show h 0 < g/8 by simpa [h] using hm))
  obtain ⟨δ,hδ,h₃,h₄,h₅⟩ := ((show ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioi 0 from self_mem_nhdsWithin).and
    (((show ∀ᶠ u : ℝ in 𝓝 0, u < 1/2 from gt_mem_nhds (by norm_num)).and (h₁.and h₂)).filter_mono
      nhdsWithin_le_nhds)).exists
  exact ⟨δ,hδ,h₃,h₄.le,h₅.le⟩

theorem ray_tau (hM : 0 < M) (hr : 0 < r) (hδ : 0 < δ) (hb : 0 < β) :
    ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ r*M^2*τ < δ*β := by
  have h : 0 < min δ (δ*β/(r*M^2)) := lt_min hδ (by positivity)
  obtain ⟨τ,hτ,hτ'⟩ := exists_between h
  exact ⟨τ,hτ,(lt_min_iff.mp hτ').1,
    (lt_div_iff₀' (by positivity)).mp (lt_min_iff.mp hτ').2⟩

end FiniteRange.HJ
