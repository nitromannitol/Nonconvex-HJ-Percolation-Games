import FiniteRange.Games.Assembly.ContactWeights

/-! H5. Normalize the probability recursion with the squared
covering number. A single large starting age handles every error. -/
open Filter Real
namespace FiniteRange.Games
open FiniteRange.Shared TailKind
noncomputable section
variable {r : TailKind} {C : ℝ} {d s : ℕ} {w : ℕ → ℝ}

def coverCost (C : ℝ) (d i : ℕ) := C^2 * (contactFactor i : ℝ)^(2*d)
def ampCost (C : ℝ) (d i : ℕ) := 2 * (4:ℝ)^(2*d) * coverCost C d i

theorem cost_ge_one (hC : 1 ≤ C) (d i : ℕ) : 1 ≤ ampCost C d i := by
  have h₁ : (1:ℝ) ≤ contactFactor i := by exact_mod_cast (show 1 ≤ contactFactor i by
    have := factor_lower i; omega)
  unfold ampCost coverCost
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (by norm_num)))
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (one_le_pow₀ h₁))

theorem cost_normalization (C : ℝ) (d i : ℕ) :
    2 * ampCost C d (i+1) * coverCost C d i ≤ ampCost C d i ^ 2 := by
  apply games_normalization (by unfold coverCost; positivity) (by positivity)
  have hf : (contactFactor (i+1):ℝ) ≤ 4*contactFactor i := by exact_mod_cast factor_ratio i
  unfold coverCost
  rw [mul_left_comm ((4:ℝ)^(2*d)),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf _) (sq_nonneg _)

def costConst (C : ℝ) (d : ℕ) := (2 * (4:ℝ)^(2*d) * (C^2 * (128:ℝ)^(2*d)))^2

theorem cost_log_bound (C : ℝ) (d : ℕ) (hs : 4 ≤ s) (i : ℕ) :
    ampCost C d i ^ 2 ≤ costConst C d * ageLog s i ^ (8*d) := by
  have hl := ageLog_lower hs i
  have hf : (contactFactor i:ℝ) ≤ 128 * ageLog s i ^ 2 := by
    unfold contactFactor
    push_cast
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1) hl 2]
  unfold ampCost coverCost costConst
  calc
    _ ≤ (2 * (4:ℝ)^(2*d) * (C^2 * (128*ageLog s i ^ 2)^(2*d)))^2 := by
      gcongr
    _ = _ := by
      simp only [mul_pow,← pow_mul]
      ring

theorem contact_cost_error (hC : 1 ≤ C) (d : ℕ) (hn : ∀ i, 0 ≤ w i)
    (hw : r.small atTop Nat.cast w) :
    ∀ᶠ s : ℕ in atTop, (∀ i, ampCost C d i ^ 2 * w (contactAge s i) ≤ 1/2) ∧
      r.small atTop (fun i => (contactAge s i:ℝ))
        (fun i => ampCost C d i ^ 2 * w (contactAge s i)) := by
  have hc : 0 < C := zero_lt_one.trans_le hC
  let y := fun n : ℕ => costConst C d * log (n:ℝ)^(8*d) * w n
  have hy : r.small atTop Nat.cast y := by
    simpa only [rpow_natCast,y] using hw.log_cost tendsto_natCast_atTop_atTop hn
      (show 0 < costConst C d by unfold costConst; positivity)
      (by positivity : 0 ≤ ((8*d:ℕ):ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hy.vanish tendsto_natCast_atTop_atTop
    (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop 4,eventually_ge_atTop N] with s hs hs'
  have hle (i) : ampCost C d i ^ 2 * w (contactAge s i) ≤ y (contactAge s i) :=
    mul_le_mul_of_nonneg_right (cost_log_bound C d hs i) (hn _)
  refine ⟨fun i => (hle i).trans (hN _ (hs'.trans (age_ge _ i))).le,?_⟩
  obtain ⟨γ,hγ,h⟩ := hy
  refine ⟨γ,hγ,?_⟩
  intro A hA
  filter_upwards [(age_top (by omega : 0 < s)).eventually (h A hA)] with i hi
  exact (hle i).trans hi

theorem contact_rate (hC : 1 ≤ C) (d : ℕ) (hn : ∀ i, 0 ≤ w i)
    (hw : r.small atTop Nat.cast w) :
    ∀ᶠ s : ℕ in atTop, ∀ p : ℕ → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, p (i+1) ≤ coverCost C d i * (p i ^ 2 + w (contactAge s i))) →
      ampCost C d 0 * p 0 ≤ 1/2 →
      r.small atTop (fun i => (contactAge s i:ℝ)) p := by
  filter_upwards [eventually_ge_atTop 4,contact_cost_error hC d hn hw] with s hs h
  intro p hp hstep hinit
  exact game_rapid_split hs hp (fun i => hn _) (cost_ge_one hC d)
    (cost_normalization C d) hstep hinit h.1 h.2

end
end FiniteRange.Games
