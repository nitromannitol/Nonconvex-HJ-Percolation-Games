import FiniteRange.Shared.GameRate

/-! Exact weak class, with the cost of a power of log absorbed for
all three game classes. -/
open Filter Real
namespace FiniteRange.Games.TailKind
open FiniteRange.Shared
variable {ι : Type*} {F : Filter ι} {T f : ι → ℝ} {γ : ℝ} {r : TailKind}

theorem weak_iff (hT : Tendsto T F atTop) :
    weak.small F T f ↔ ∃ C > (0:ℝ), ∃ c > (0:ℝ), ∃ γ > (0:ℝ),
      ∀ᶠ n in F, f n ≤ C * exp (-c * (log (T n))^γ) := by
  constructor
  · rintro ⟨γ,hγ,h⟩
    change 0 < γ at hγ
    exact ⟨1,one_pos,1,one_pos,γ,hγ,by simpa [weight,hγ.ne'] using h 1 one_pos⟩
  rintro ⟨C,hC,c,hc,a,ha,hf⟩
  have h := half_pos ha
  refine ⟨a/2,h,?_⟩
  intro A hA
  have ht := (tendsto_rpow_atTop h).comp (tendsto_log_atTop.comp hT)
  filter_upwards [hf,ht.eventually (eventually_ge_atTop ((A+|log C|)/c)),
    ht.eventually (eventually_ge_atTop 1),(tendsto_log_atTop.comp hT).eventually
      (eventually_gt_atTop 0)] with n hn hb h₁ h₂
  let u := log (T n)^(a/2)
  change (A+|log C|)/c ≤ u at hb
  change 1 ≤ u at h₁
  have hw : log (T n)^a = u*u := by
    unfold u
    rw [← rpow_add (show 0 < log (T n) from h₂),add_halves]
  apply hn.trans
  rw [weight,if_neg h.ne',hw,← exp_log hC,← exp_add,exp_le_exp]
  change log C + -c*(u*u) ≤ -A*u
  linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hb) (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left h₁ (abs_nonneg (log C)),le_abs_self (log C)]

theorem loglog_le_weight (hT : Tendsto T F atTop) (hγ : 0 ≤ γ) :
    ∀ᶠ n in F, log (log (T n)) ≤ weight γ (T n) := by
  rcases hγ.eq_or_lt with h | h
  · simp [weight,h.symm]
  have ht := tendsto_log_atTop.comp hT
  filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop h).bound one_pos),
    ht.eventually (eventually_ge_atTop 1)] with n hn hn'
  change 1 ≤ log (T n) at hn'
  rw [weight,if_neg h.ne']
  simpa only [Function.comp_apply,Real.norm_of_nonneg (log_nonneg hn'),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hn') γ),one_mul] using hn

theorem small.log_cost (hf : r.small F T f) (hT : Tendsto T F atTop)
    (hn : ∀ n, 0 ≤ f n) {C b : ℝ} (hC : 0 < C) (hb : 0 ≤ b) :
    r.small F T (fun n => C * log (T n)^b * f n) := by
  obtain ⟨γ,hγ,h⟩ := hf
  have hg := nonneg hγ
  refine ⟨γ,hγ,h.absorb (C := b+1) (by linarith) ?_⟩
  filter_upwards [loglog_le_weight hT hg,(weight_top hT hg).eventually
    (eventually_ge_atTop (log C)),(tendsto_log_atTop.comp hT).eventually
      (eventually_gt_atTop 0)] with n hl hw ht
  change 0 < log (T n) at ht
  refine mul_le_mul_of_nonneg_right ?_ (hn n)
  rw [← log_le_iff_le_exp (mul_pos hC (rpow_pos_of_pos ht b)),
    log_mul hC.ne' (rpow_pos_of_pos ht b).ne',log_rpow ht]
  linarith [mul_le_mul_of_nonneg_left hl hb]

end FiniteRange.Games.TailKind
