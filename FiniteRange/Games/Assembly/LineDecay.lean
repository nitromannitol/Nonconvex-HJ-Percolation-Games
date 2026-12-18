import FiniteRange.Shared.LogTail

/-! L8–9. A single product recurrence upgrades a vanishing exterior
error to the first strong class and a strong error to the next class.
Use real radii and absorb the additive correction directly. -/
open Filter Real
namespace FiniteRange.Games
open FiniteRange.Shared

private theorem power_drop (i : ℕ) {R L : ℝ} (hL : 1 < L) (hR : L ≤ R) :
    log R ^ (i+1) - log (R/L) ^ (i+1) ≤
      log L * ((i+1:ℕ):ℝ) * log R ^ i := by
  have hl := zero_lt_one.trans hL
  have hr := hl.trans_le hR
  have h₀ := log_nonneg (hL.le.trans hR)
  have h₁ := log_nonneg ((one_le_div hl).mpr hR)
  have h₂ : log R - log (R/L) = log L := by rw [log_div hr.ne' hl.ne']; ring
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
  rw [h₂,abs_of_nonneg (log_nonneg hL.le),abs_of_nonneg h₀,abs_of_nonneg h₁,
    max_eq_left (by linarith only [h₂,log_nonneg hL.le] : log (R/L) ≤ log R),Nat.add_sub_cancel]

private theorem bounded_by_scaling (f : ℝ → ℝ) {L r : ℝ} (hL : 1 < L) (hr : L ≤ r)
    {B : ℝ} (hb : ∀ x ∈ Set.Icc 1 r, f x ≤ B)
    (hs : ∀ x, r ≤ x → 1 ≤ x/L ∧ f (x/L) ≤ B → f x ≤ B) :
    ∀ x, 1 ≤ x → f x ≤ B := by
  have hl := zero_lt_one.trans hL
  have h (n : ℕ) : ∀ x, 1 ≤ x → x ≤ r*L^n → f x ≤ B := by
    induction n with
    | zero => exact fun x hx hx' => hb x ⟨hx,by simpa using hx'⟩
    | succ n ih =>
      intro x hx hx'
      by_cases hx0 : x ≤ r
      · exact hb x ⟨hx,hx0⟩
      have hdiv : x/L ≤ r*L^n := (div_le_iff₀ hl).mpr (by rwa [pow_succ,← mul_assoc] at hx')
      by_cases hsmall : 1 ≤ x/L
      · exact hs x (le_of_not_ge hx0) ⟨hsmall,ih _ hsmall hdiv⟩
      exact False.elim (hsmall ((one_le_div hl).mpr (by linarith)))
  intro x hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x hL
  exact h n x hx (hn.le.trans (le_mul_of_one_le_left (by positivity) (hL.le.trans hr)))

theorem line_decay {f Q g : ℝ → ℝ} {L : ℝ} (hL : 1 < L) (i : ℕ)
    (hf : ∀ R, 0 ≤ f R ∧ f R ≤ 1)
    (hQ : LogTail i Q) (hg : LogTail (i+1) g)
    (hs : ∀ᶠ R in atTop, f R ≤ Q R * f (R/L) + g R) : LogTail (i+1) f := by
  intro A hA
  let a := A+1
  have ha : 0 < a := by dsimp [a]; positivity
  let w := fun R => exp (a * log R ^ (i+1))
  let b := a * (log L * ((i+1:ℕ):ℝ)) + 1
  have hb : 0 < b := by have := log_pos hL; dsimp [b]; positivity
  obtain ⟨r,hr⟩ := eventually_atTop.mp
    ((((hQ b hb).and (hg a ha)).and hs).and
      ((eventually_ge_atTop L).and (tendsto_log_atTop.eventually (eventually_ge_atTop 1))))
  have hrL : L ≤ r := (hr r le_rfl).2.1
  let B := 2 + w r
  have hB : 2 ≤ B := le_add_of_nonneg_right (exp_pos _).le
  have hbase (x : ℝ) (hx : x ∈ Set.Icc 1 r) : w x * f x ≤ B := by
    refine (mul_le_of_le_one_right (exp_pos _).le (hf x).2).trans ?_
    refine le_trans ?_ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_nonneg hx.1)
      (log_le_log (zero_lt_one.trans_le hx.1) hx.2) _) ha.le)
  have hstep (x : ℝ) (hx : r ≤ x) (ih : 1 ≤ x/L ∧ w (x/L) * f (x/L) ≤ B) :
      w x * f x ≤ B := by
    obtain ⟨⟨⟨hq,hg'⟩,hs'⟩,hxl,hlog⟩ := hr x hx
    have hprod : w x * Q x ≤ w (x/L)/2 := by
      apply (mul_le_mul_of_nonneg_left hq (exp_pos _).le).trans
      unfold w
      rw [← exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
        (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp]
      dsimp [b]
      linarith only [mul_le_mul_of_nonneg_left (power_drop i hL hxl) ha.le,one_le_pow₀ hlog (n:=i)]
    have herr : w x * g x ≤ 1 := by
      apply (mul_le_mul_of_nonneg_left hg' (exp_pos _).le).trans
      rw [← exp_add,neg_mul,add_neg_cancel,exp_zero]
    apply (mul_le_mul_of_nonneg_left hs' (exp_pos _).le).trans
    rw [mul_add,← mul_assoc]
    linarith only [mul_le_mul_of_nonneg_right hprod (hf (x/L)).1,ih.2,hB,herr]
  have hall := bounded_by_scaling (fun x => w x*f x) hL hrL hbase hstep
  filter_upwards [eventually_ge_atTop 1,
    (logPower_tendsto (Nat.succ_ne_zero i)).eventually (eventually_ge_atTop (log B))]
    with x hx hlog
  apply le_of_mul_le_mul_left _ (show 0 < w x from exp_pos _)
  apply (hall x hx).trans
  unfold w
  rw [← exp_add,← log_le_iff_le_exp (show 0 < B by linarith only [hB])]
  dsimp [a]
  change log B ≤ log x ^ (i+1) at hlog
  linarith only [hlog]

end FiniteRange.Games
