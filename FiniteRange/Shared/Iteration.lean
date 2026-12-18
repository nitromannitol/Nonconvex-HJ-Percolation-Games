import FiniteRange.Shared.Recursion
import FiniteRange.Shared.Rapid
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity

/-! Quantitative propagation through the contact recursion. -/
open Real Filter Topology
namespace FiniteRange.Shared

theorem eventually_dominated_by_two_pow (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * (n : ℝ)^k ≤ log 2 * 2^n := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt k (one_lt_two : (1:ℝ) < 2)).eventually
    (gt_mem_nhds (div_pos (log_pos one_lt_two) hA))
  filter_upwards [he] with n hn
  have hn' := (lt_div_iff₀ hA).mp hn
  rw [div_mul_eq_mul_div] at hn'
  linarith [(div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hn']

theorem rapid_contact {x y L : ℕ → ℝ}
    (hx : ∀ i, 0 ≤ x i)
    (step : ∀ i, x (i+1) ≤ max (x i ^ 2) (y i))
    (init : x 0 ≤ 1/2) (small : ∀ i, y i ≤ 1/2)
    (mono : Monotone L) (pos : ∀ i, 0 ≤ L i)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (k : ℕ)
    (scale : ∀ᶠ j : ℕ in atTop, L (3*j) ≤ D * L j)
    (poly : ∀ᶠ j : ℕ in atTop, L (3*j) ≤ C * (j:ℝ)^k)
    (err : Rapid atTop L y) : Rapid atTop L x := by
  intro A hA
  have hd := eventually_dominated_by_two_pow k (mul_pos hA hC)
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.mp
    (scale.and (poly.and (hd.and (err (A*D) (mul_pos hA hD)))))
  filter_upwards [eventually_ge_atTop (2*j₀+2)] with i hi
  let j := i/2
  have hj : j₀ ≤ j := by unfold j; omega
  have hij : i ≤ 3*j := by unfold j; omega
  have hji : j ≤ i-j := by unfold j; omega
  obtain ⟨hs,hp,h2,_⟩ := hj₀ j hj
  have he : exp (-A * L i) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA.le) (pos i))
  have hxe := contact_window hx step j (i-j) (contact_invariant hx step init small j) he
    (fun m hm _ => by
      refine (hj₀ m (hj.trans hm)).2.2.2.trans (exp_le_exp.mpr ?_)
      have hl := (mono hij).trans (hs.trans (mul_le_mul_of_nonneg_left (mono hm) hD.le))
      linarith only [mul_le_mul_of_nonneg_left hl hA.le])
  rw [Nat.add_sub_of_le (show j ≤ i by omega)] at hxe
  refine hxe.trans (max_le ?_ le_rfl)
  have hhalf : (1/2 : ℝ) = exp (-log 2) := by
    rw [exp_neg, exp_log zero_lt_two, one_div]
  rw [hhalf, ← exp_nat_mul, exp_le_exp]
  push_cast
  have hpow := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) hji
  linarith only [mul_le_mul_of_nonneg_left ((mono hij).trans hp) hA.le, h2,
    mul_le_mul_of_nonneg_left hpow (log_nonneg one_le_two)]

/-- Apply the preceding argument to the unnormalized probabilities. -/
theorem rapid_split {p w a b L : ℕ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 1 ≤ a i)
    (hc : ∀ i, 2 * a (i+1) * b i ≤ a i ^ 2)
    (step : ∀ i, p (i+1) ≤ b i * (p i ^ 2 + w i))
    (init : a 0 * p 0 ≤ 1/2) (small : ∀ i, a i ^ 2 * w i ≤ 1/2)
    (mono : Monotone L) (pos : ∀ i, 0 ≤ L i)
    {D C : ℝ} (hD : 0 < D) (hC : 0 < C) (k : ℕ)
    (scale : ∀ᶠ j : ℕ in atTop, L (3*j) ≤ D * L j)
    (poly : ∀ᶠ j : ℕ in atTop, L (3*j) ≤ C * (j:ℝ)^k)
    (err : Rapid atTop L (fun i => a i ^ 2 * w i)) : Rapid atTop L p := by
  have h0 (i : ℕ) := zero_le_one.trans (ha i)
  have h := rapid_contact (x := fun i => a i * p i)
    (fun i => mul_nonneg (h0 i) (hp i))
    (fun i => normalize_contact (h0 _) (hw i) (hc i) (step i))
    init small mono pos hD hC k scale poly err
  exact h.mono (Eventually.of_forall fun i => le_mul_of_one_le_left (hp i) (ha i))

end FiniteRange.Shared
