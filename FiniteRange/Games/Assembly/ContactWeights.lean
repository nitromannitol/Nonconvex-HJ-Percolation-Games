import FiniteRange.Games.Assembly.ContactScales
import FiniteRange.Games.Assembly.WeakRate
import FiniteRange.Shared.Iteration

/-! Numerical iteration for each of the weak, strong and inverse-log
tail classes along the lattice contact scales. -/
open Filter Real
namespace FiniteRange.Games
open FiniteRange.Shared TailKind
variable {s : ℕ} {γ : ℝ}

theorem ageLog_one (hs : 4 ≤ s) (i : ℕ) : 1 ≤ ageLog s i :=
  (le_add_of_nonneg_left (Nat.cast_nonneg i)).trans (ageLog_lower hs i)

theorem ageWeight_nonneg (hs : 4 ≤ s) (_hγ : 0 ≤ γ) (i : ℕ) :
    0 ≤ weight γ (contactAge s i) := by
  rw [weight]
  split
  · exact log_nonneg (ageLog_one hs _)
  exact rpow_nonneg (zero_le_one.trans (ageLog_one hs _)) γ

theorem ageWeight_mono (hs : 4 ≤ s) (hγ : 0 ≤ γ) :
    Monotone (fun i => weight γ (contactAge s i)) := by
  intro i j hij
  have hp := age_pos (by omega : 0 < s) i
  have hl := log_le_log (by positivity : (0:ℝ) < contactAge s i)
    (Nat.cast_le.mpr (age_mono s hij))
  have h₁ := zero_lt_one.trans_le (ageLog_one hs i)
  simp only [weight]
  split
  · exact log_le_log h₁ hl
  exact rpow_le_rpow h₁.le hl hγ

theorem ageWeight_three (hs : 4 ≤ s) (hγ : 0 ≤ γ) :
    ∃ D > (0:ℝ), ∀ᶠ i : ℕ in atTop,
      weight γ (contactAge s (3*i)) ≤ D * weight γ (contactAge s i) := by
  have hp (i : ℕ) := zero_lt_one.trans_le (ageLog_one hs i)
  rcases hγ.eq_or_lt with he | he
  · subst γ
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop 5] with i hi
    have hh := log_le_log (hp _) (ageLog_three hs i)
    rw [log_mul (by norm_num) (hp _).ne'] at hh
    have h₆ : (6:ℝ) ≤ ageLog s i := by
      linarith [ageLog_lower hs i,show (5:ℝ) ≤ i by exact_mod_cast hi]
    simp only [weight,if_true]
    change log (ageLog s (3*i)) ≤ 2 * log (ageLog s i)
    linarith [log_le_log (by norm_num : (0:ℝ)<6) h₆]
  refine ⟨(6:ℝ)^γ,by positivity,Eventually.of_forall fun i => ?_⟩
  simp only [weight,if_neg he.ne']
  have hh := rpow_le_rpow (hp _).le (ageLog_three hs i) hγ
  rwa [mul_rpow (by norm_num) (hp _).le] at hh

theorem ageWeight_poly (hs : 4 ≤ s) (γ : ℝ) :
    ∃ C > (0:ℝ), ∃ k : ℕ, ∀ᶠ i : ℕ in atTop, weight γ (contactAge s (3*i)) ≤ C*(i:ℝ)^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 γ)
  have hk' : (1:ℝ) ≤ k := (le_max_left _ _).trans hk.le
  have hlog : 0 ≤ log s := log_nonneg (by exact_mod_cast (show 1 ≤ s by omega))
  refine ⟨(6*(log s+512))^k,by positivity,3*k,?_⟩
  filter_upwards [ageLog_poly hs] with i hi
  have hl := ageLog_one hs (3*i)
  rw [pow_mul,← mul_pow]
  apply le_trans _ (pow_le_pow_left₀ (zero_le_one.trans hl) hi k)
  rw [weight,← rpow_natCast]
  split
  · have ht := rpow_le_rpow_of_exponent_le hl hk'
    rw [rpow_one] at ht
    exact (log_le_self (zero_lt_one.trans_le hl).le).trans ht
  exact rpow_le_rpow_of_exponent_le hl ((le_max_right _ _).trans hk.le)

theorem game_rapid_split (hs : 4 ≤ s) {r : TailKind} {p w a b : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 1 ≤ a i)
    (hc : ∀ i, 2 * a (i+1) * b i ≤ a i ^ 2)
    (step : ∀ i, p (i+1) ≤ b i * (p i ^ 2 + w i))
    (init : a 0 * p 0 ≤ 1/2) (small : ∀ i, a i ^ 2 * w i ≤ 1/2)
    (err : r.small atTop (fun i => contactAge s i) (fun i => a i ^ 2 * w i)) :
    r.small atTop (fun i => contactAge s i) p := by
  obtain ⟨γ,hγ,he⟩ := err
  have h := nonneg hγ
  obtain ⟨D,hD,hscale⟩ := ageWeight_three hs h
  obtain ⟨C,hC,k,hpoly⟩ := ageWeight_poly hs γ
  exact ⟨γ,hγ,rapid_split hp hw ha hc step init small (ageWeight_mono hs h)
    (ageWeight_nonneg hs h) hD hC k hscale hpoly he⟩

end FiniteRange.Games
