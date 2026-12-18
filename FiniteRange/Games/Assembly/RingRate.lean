import FiniteRange.Games.Assembly.RingCover

/-! H8. At strong power i+1 the one-radius estimate uses power i.
For i=0 only convergence of the probability to zero is needed. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

theorem rapid_zero {f : ℕ → ℝ} (h : (vanishing atTop).small f) :
    Rapid atTop (fun n : ℕ => log n ^ (0:ℕ)) f := by
  intro B _
  simpa only [pow_zero,mul_one] using (h _ (exp_pos (-B))).mono (fun _ h => h.le)

private theorem log_window {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, ∀ L R : ℝ, L ≤ log N/4 → N*exp (-L) ≤ R →
      ∀ n : ℕ, a*R ≤ n → 0 < n ∧ log N/2 ≤ log n := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (-4*log a))] with N hN hlarge
  intro L R hL hR n hn
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  have hl := (mul_le_mul_of_nonneg_left hR ha.le).trans hn
  have hp : 0 < a*(N*exp (-L)) := by positivity
  have hb := log_le_log hp hl
  rw [log_mul ha.ne' (by positivity),log_mul hpos.ne' (exp_pos _).ne',log_exp] at hb
  change -4*log a ≤ log N at hlarge
  exact ⟨by exact_mod_cast hp.trans_le hl,by linarith only [hb,hlarge,hL]⟩

theorem rapid_window {f : ℕ → ℝ} {i : ℕ} (h : Rapid atTop (fun n : ℕ => log n ^ i) f)
    {a : ℝ} (ha : 0 < a) {B : ℝ} (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ L R : ℝ, L ≤ log N/4 → N*exp (-L) ≤ R →
      ∀ n : ℕ, a*R ≤ n → f n ≤ exp (-B*log N^i) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h (B*2^i) (by positivity))
  filter_upwards [log_window ha,eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2*log k))] with N hw hN hlarge
  intro L R hL hR n hn
  obtain ⟨hp,hl⟩ := hw L R hL hR n hn
  have hkn : k ≤ n := by
    by_contra! ht
    have hh := log_le_log (by exact_mod_cast hp : 0 < (n:ℝ)) (Nat.cast_le.mpr ht.le)
    change 2*log k < log N at hlarge
    linarith only [hlarge,hl,hh]
  apply (hk n hkn).trans
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hB.le
  exact pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hN)) (by linarith only [hl]) _

theorem absorb_count {x : ℝ} (hx : 1 ≤ x) {C : ℝ} (hC : 0 ≤ C) (B : ℝ) :
    C*exp (-(B+C)*x) ≤ exp (-B*x) := by
  have hc : C ≤ exp (C*x) := (le_mul_of_one_le_right hC hx).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans ?_
  rw [← exp_add,show C*x+ -(B+C)*x = -B*x by ring]

theorem ring_min_top {L : ℕ → ℝ} (hL : ∀ᶠ n : ℕ in atTop, L n ≤ log n/4) :
    Tendsto (fun n : ℕ => (n:ℝ)*exp (-L n)) atTop atTop := by
  have ht := tendsto_exp_atTop.comp
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 3/4)).mpr
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [hL,eventually_gt_atTop 0] with n hn hn'
  change exp (3/4*log n) ≤ _
  rw [← log_le_log_iff (exp_pos _) (by positivity : 0 < (n:ℝ)*exp (-L n)),
    log_exp,log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith only [hn]

end
end FiniteRange.Games
