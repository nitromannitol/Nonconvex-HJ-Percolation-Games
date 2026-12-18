import FiniteRange.Games.SpatialTrials
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! C7: all sufficiently large scales contain successful translated
tests in a proportional interval along the first planar coordinate.
The power saving in X13 gives summable failure probabilities. -/

open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped ENNReal

namespace FiniteRange.Games.Counterexample

noncomputable section

def trialCount (ω : ℝ) (W n : ℕ) : ℕ := ⌊ω*(n:ℝ)/(6*(W:ℝ))⌋₊+1

def trialCenter (W k : ℕ) (i : Fin k) : PlaneSite := (((6*W*i.val:ℕ):ℤ),0)

theorem trialCenter_transverse (W k : ℕ) (i : Fin k) :
    transverse (trialCenter W k i) = (6*W*i.val:ℕ) := by simp [trialCenter,transverse]

theorem trialCenter_in_interval {ω : ℝ} (hω : 0 ≤ ω) {W n : ℕ} (hW : 0 < W)
    (i : Fin (trialCount ω W n)) : ((trialCenter W _ i).1:ℝ) ≤ ω*n := by
  have hi : i.val ≤ ⌊ω*(n:ℝ)/(6*(W:ℝ))⌋₊ := by
    have h := i.isLt
    unfold trialCount at h
    omega
  have hle := Nat.floor_le (by positivity : 0 ≤ ω*(n:ℝ)/(6*(W:ℝ)))
  have hi' : (i.val:ℝ) ≤ ω*(n:ℝ)/(6*(W:ℝ)) := (by exact_mod_cast hi : (i.val:ℝ) ≤ _).trans hle
  have h := (le_div_iff₀ (by positivity : 0 < 6*(W:ℝ))).mp hi'
  simpa [trialCenter,Nat.cast_mul,Int.cast_natCast,mul_comm,mul_left_comm,mul_assoc] using h

theorem trialCenters_separated {W : ℕ} (hW : 0 < W) {k : ℕ}
    (i j : Fin k) (hne : i ≠ j) :
    4*(W:ℤ) < |transverse (trialCenter W k i)-transverse (trialCenter W k j)| := by
  rw [trialCenter_transverse,trialCenter_transverse]
  push_cast
  rw [← mul_sub_left_distrib,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (6:ℤ)*(W:ℤ))]
  have hdiff : (i.val:ℤ)-(j.val:ℤ) ≠ 0 := by
    intro he
    exact hne (Fin.ext (by omega))
  have hd : 1 ≤ |(i.val:ℤ)-(j.val:ℤ)| := by
    rcases lt_or_gt_of_ne hdiff with h|h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (6:ℤ)*(W:ℤ))]

/-- X13 gives a positive power many trials on every proportional interval.
The scale m may vary with n, provided it tends to infinity and m≤n. -/
theorem trialCount_power_lower (w m : ℕ → ℕ) (hw : Tendsto w atTop atTop)
    (hm : Tendsto m atTop atTop) (hmn : ∀ n, m n ≤ n)
    (hX13 : X13SublinearWidth w) {ω : ℝ} (hω : 0 < ω) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
      c*(n:ℝ)^ε ≤ (trialCount ω (roundedWidth (w (m n))) n:ℝ) := by
  obtain ⟨c₀,ε₀,hc₀,hε₀,hpow⟩ := hX13
  let ε := min ε₀ (1/2)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hε₁ : ε ≤ 1/2 := min_le_right _ _
  refine ⟨ω*c₀/12,ε,by positivity,hε,?_⟩
  filter_upwards [hm.eventually hpow,hm.eventually (eventually_ge_atTop 1),
    (hw.comp hm).eventually (eventually_ge_atTop 4)] with n hn hm₁ hw₁
  let W := roundedWidth (w (m n))
  change 4 ≤ w (m n) at hw₁
  have hW : 0 < W := by dsimp [W,roundedWidth]; omega
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hm₁.trans (hmn n)
  have hm₁' : 1 ≤ (m n:ℝ) := by exact_mod_cast hm₁
  have hmn' : (m n:ℝ) ≤ n := by exact_mod_cast hmn n
  have hR : (W:ℝ) ≤ 2*(w (m n):ℝ) := by
    exact_mod_cast (show W ≤ 2*w (m n) by dsimp [W,roundedWidth]; omega)
  have hp₁ : (m n:ℝ)^(1-ε₀) ≤ (m n:ℝ)^(1-ε) :=
    Real.rpow_le_rpow_of_exponent_le hm₁' (by dsimp [ε]; linarith [min_le_left ε₀ (1/2)])
  have hp₂ : (m n:ℝ)^(1-ε) ≤ (n:ℝ)^(1-ε) :=
    Real.rpow_le_rpow (by positivity) hmn' (by linarith)
  have hWpow : c₀*W ≤ 2*(n:ℝ)^(1-ε) := by
    have h := mul_le_mul_of_nonneg_left hR hc₀.le
    linarith [hp₁.trans hp₂]
  have hden : 0 < 6*(W:ℝ) := by positivity
  have hcount : ω*(n:ℝ)/(6*W) ≤ (trialCount ω W n:ℝ) := by
    unfold trialCount
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hmul := mul_le_mul_of_nonneg_left hWpow (show 0 ≤ (n:ℝ)^ε by positivity)
  have hprod : (n:ℝ)^(1-ε)*(n:ℝ)^ε = n := by
    rw [← Real.rpow_add (by positivity)]
    rw [sub_add_cancel,Real.rpow_one]
  have hmul' : (c₀*(W:ℝ))*(n:ℝ)^ε ≤ 2*(n:ℝ) := by
    calc
      _ = (n:ℝ)^ε*(c₀*W) := by ring
      _ ≤ (n:ℝ)^ε*(2*(n:ℝ)^(1-ε)) := hmul
      _ = 2*((n:ℝ)^(1-ε)*(n:ℝ)^ε) := by ring
      _ = _ := by rw [hprod]
  apply le_trans _ hcount
  apply (le_div_iff₀ hden).mpr
  have h := mul_le_mul_of_nonneg_left hmul' (by positivity : 0 ≤ ω/2)
  nlinarith

theorem summable_stretched_exp {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Summable (fun n : ℕ => Real.exp (-c*(n:ℝ)^ε)) := by
  apply Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => (n:ℝ)^(-2:ℝ))
    (Real.summable_nat_rpow.mpr (by norm_num))
  have ho := (isLittleO_log_rpow_atTop hε).bound (show 0 < c/2 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ho,eventually_ge_atTop 1] with n hn hn₁
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hl := Real.log_nonneg hn'
  simp only [Real.norm_eq_abs,abs_of_nonneg hl] at hn
  rw [abs_of_nonneg (show 0 ≤ (n:ℝ)^ε by positivity)] at hn
  have hle : -c*(n:ℝ)^ε ≤ -2*Real.log n := by linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp (-2*Real.log n) := Real.exp_le_exp.mpr hle
    _ = _ := by rw [Real.rpow_def_of_pos (by positivity)]; congr 1; ring

/-- All sufficiently large scales contain a successful trial almost
surely for any finite-support event family satisfying the actual width
and lower-probability conditions. Applies to either LongTest or ShortTest. -/
theorem spatial_trials_eventually (p : unitInterval) (w m : ℕ → ℕ)
    (hw : Tendsto w atTop atTop) (hm : Tendsto m atTop atTop) (hmn : ∀ n, m n≤n)
    (hX13 : X13SublinearWidth w) {ω : ℝ} (hω : 0 < ω)
    (E : ℕ → Set (BondField PlaneSite)) (S : ℕ → Finset (PlaneSite×Bool))
    {a : ℝ} (ha : 0 < a) (hE : ∀ n, ReadsOnly (E n) (S n))
    (hprob : ∀ᶠ n in atTop, a ≤ (bondLaw PlaneSite p).real (E n))
    (hwidth : ∀ᶠ n in atTop, ∀ b ∈ S n, |transverse b.1| ≤
      2*(roundedWidth (w (m n)):ℤ)) :
    ∀ᵐ field ∂bondLaw PlaneSite p, ∀ᶠ n in atTop,
      ∃ i : Fin (trialCount ω (roundedWidth (w (m n))) n),
        shiftBond (trialCenter (roundedWidth (w (m n))) _ i) field ∈ E n := by
  let W := fun n => roundedWidth (w (m n))
  let K := fun n => trialCount ω (W n) n
  let F (n : ℕ) : Set (BondField PlaneSite) := {field |
    ∀ i : Fin (K n), shiftBond (trialCenter (W n) _ i) field ∉ E n}
  obtain ⟨c,ε,hc,hε,hK⟩ := trialCount_power_lower w m hw hm hmn hX13 hω
  have htail : ∀ᶠ n in atTop,
      (bondLaw PlaneSite p).real (F n) ≤ Real.exp (-(a*c)*(n:ℝ)^ε) := by
    filter_upwards [hprob,hwidth,hK,(hw.comp hm).eventually (eventually_ge_atTop 4)] with n hp hs hk hw₁
    change 4 ≤ w (m n) at hw₁
    have hW : 0 < W n := by dsimp [W,roundedWidth]; omega
    have hd : Pairwise fun (i j : Fin (K n)) =>
        Disjoint (shiftedSupport (trialCenter (W n) _ i) (S n))
          (shiftedSupport (trialCenter (W n) _ j) (S n)) := by
      intro i j hij
      apply shiftedSupport_disjoint hs hs
      change 2*(2*(W n:ℤ)) < _
      rw [show 2*(2*(W n:ℤ)) = 4*(W n:ℤ) by ring]
      exact trialCenters_separated hW i j hij
    have hf := shifted_trials_failure_le p (S n) (E n) (hE n) (trialCenter (W n) (K n)) hd ha.le hp
    exact hf.trans (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hk ha.le]))
  have hsum : Summable (fun n => (bondLaw PlaneSite p).real (F n)) :=
    Summable.of_norm_bounded_eventually_nat (summable_stretched_exp (mul_pos ha hc) hε)
      (htail.mono fun n hn => by simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn)
  have hl : (∑' n, bondLaw PlaneSite p (F n)) ≠ ∞ := by
    have h := hsum.tsum_ofReal_ne_top
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  filter_upwards [ae_eventually_notMem hl] with field hf
  filter_upwards [hf] with n hn
  simpa only [F,K,W,Set.mem_setOf_eq,not_forall,not_not] using hn

end
end FiniteRange.Games.Counterexample
