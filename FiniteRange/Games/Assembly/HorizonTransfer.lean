import FiniteRange.Games.Assembly.ContactCosts

/-! H6. The age immediately before the bracketing pair is small
enough for the record comparison and large enough for the class bound. -/
open Filter Real
namespace FiniteRange.Games
open FiniteRange.Shared TailKind
variable {s : ℕ}

theorem bracket_age (hs : 0 < s) (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ i ≥ j, contactAge s (i+1) ≤ N ∧ N < contactAge s (i+2) := by
  filter_upwards [eventually_ge_atTop (contactAge s (j+1))] with N hN
  have he : ∃ i, N < contactAge s (i+2) := by
    obtain ⟨i,hi⟩ := ((age_top hs).eventually (eventually_gt_atTop N)).exists
    exact ⟨i,hi.trans_le (age_mono _ (by omega))⟩
  have h := Nat.find_spec he
  have hj : j ≤ Nat.find he := by
    by_contra! hlt
    exact (not_le.mpr h) ((age_mono _ (by omega)).trans hN)
  refine ⟨_,hj,?_,h⟩
  by_cases hz : Nat.find he = 0
  · rw [hz]
    exact (age_mono _ (by omega)).trans hN
  have ht := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  rw [show Nat.find he - 1 + 2 = Nat.find he + 1 by omega] at ht
  exact le_of_not_gt ht

theorem weight_age_upper (hs : 4 ≤ s) {γ : ℝ} (hγ : 0 ≤ γ)
    {N i : ℕ} (hi : 1 ≤ i) (hl : contactAge s (i+1) ≤ N)
    (hu : N < contactAge s (i+2)) :
    weight γ N ≤ weight γ (contactAge s (3*i)) := by
  have hn : 1 ≤ log (N:ℝ) := (ageLog_one hs (i+1)).trans
    (log_le_log (by exact_mod_cast age_pos (by omega : 0 < s) _) (Nat.cast_le.mpr hl))
  have hm : log (N:ℝ) ≤ log (contactAge s (3*i)) := by
    have ht := (age_pos (by omega : 0 < s) _).trans_le hl
    exact log_le_log (by positivity) (Nat.cast_le.mpr (hu.le.trans (age_mono _ (by omega))))
  unfold weight
  split
  · exact log_le_log (by linarith) hm
  exact rpow_le_rpow (by linarith) hm hγ

theorem bracket_rate (hs : 4 ≤ s) {r : TailKind} {p f : ℕ → ℝ}
    (hp : r.small atTop (fun i => (contactAge s i:ℝ)) p)
    (h : ∀ᶠ i : ℕ in atTop, ∀ N : ℕ, contactAge s (i+1) ≤ N →
      N < contactAge s (i+2) → f N ≤ p i) :
    r.small atTop Nat.cast f := by
  obtain ⟨γ,hγ,hy⟩ := hp
  obtain ⟨D,hD,hd⟩ := ageWeight_three hs (nonneg hγ)
  refine ⟨γ,hγ,fun A hA => ?_⟩
  obtain ⟨j,hj⟩ := eventually_atTop.mp (h.and (hd.and
    ((hy (A*D) (mul_pos hA hD)).and (eventually_ge_atTop 1))))
  filter_upwards [bracket_age (by omega : 0 < s) j] with N hN
  obtain ⟨i,hij,hl,hu⟩ := hN
  obtain ⟨hb,h₁,h₂,hi⟩ := hj i hij
  refine (hb N hl hu).trans (h₂.trans (exp_le_exp.mpr ?_))
  have hh := (weight_age_upper hs (nonneg hγ) hi hl hu).trans h₁
  linarith [mul_le_mul_of_nonneg_left hh hA.le]

theorem record_window (s : ℕ) {η : ℝ} (hη : 0 < η) (D M c : ℝ) :
    ∀ᶠ i : ℕ in atTop, ∀ N : ℕ, contactAge s (i+1) ≤ N →
      D*contactAge s i + (M+|c|)*contactAge s i ≤ η*N := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((D+M+|c|)/η))] with i hi
  intro N hl
  have h₁ : i ≤ contactFactor i := by unfold contactFactor; nlinarith
  have h₂ : (i:ℝ)*contactAge s i ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right (contactAge s i) h₁).trans hl
  have h₃ := (div_le_iff₀ hη).mp hi
  linarith [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) (contactAge s i)),
    mul_le_mul_of_nonneg_left h₂ hη.le]

end FiniteRange.Games
