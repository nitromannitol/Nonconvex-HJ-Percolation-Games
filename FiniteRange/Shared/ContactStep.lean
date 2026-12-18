import FiniteRange.Shared.ContactProbability
import FiniteRange.HJ.ContactBridge

/-! Exact HJ scale parameters in the probability recurrence. -/
namespace FiniteRange.HJ
open MeasureTheory ProbabilityTheory Set Metric
noncomputable section

def coverBase (d : ℕ) : ℝ := (256 * (d+1 : ℝ) + 1) ^ (2*d) + 2

theorem coverBase_gt (d : ℕ) : 1 < coverBase d := by
  unfold coverBase
  linarith [show 0 ≤ (256 * (d+1 : ℝ) + 1) ^ (2*d) by positivity]

theorem coverBase_bound (d i : ℕ) {R : ℝ} (hR : 0 < R) :
    ((4 * (64 * 2^i * R) * (d+1 : ℝ) / R + 1)^d)^2 ≤ coverBase d ^ (i+1) := by
  let K := 256 * (d+1 : ℝ) + 1
  have hk : 2 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1 : (1:ℝ) ≤ 2^i := one_le_pow₀ one_le_two
  have h2 : 4 * (64 * 2^i * R) * (d+1 : ℝ) / R + 1 ≤ K ^ (i+1) := by
    calc
      _ = 256 * (d+1 : ℝ) * 2^i + 1 := by field_simp; ring
      _ ≤ K * 2^i := by unfold K; linarith
      _ ≤ K * K^i := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le_two hk i) (zero_le_two.trans hk)
      _ = _ := (pow_succ' K i).symm
  rw [← pow_mul, Nat.mul_comm d 2]
  refine (pow_le_pow_left₀ (by positivity) h2 (2*d)).trans ?_
  rw [← pow_mul, Nat.mul_comm (i+1), pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_two.trans hk) _)
    (le_add_of_nonneg_right zero_le_two) _

def contactSlope (u : ℝ) (i : ℕ) := u * (1 + (2:ℝ)^(-(i:ℤ)))

theorem contactSlope_anti {u : ℝ} (hu : 0 < u) (i : ℕ) :
    contactSlope u (i+1) ≤ contactSlope u i := by
  simp only [contactSlope,zpow_neg,zpow_natCast]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (inv_anti₀ (by positivity : (0:ℝ) < 2^i)
      (pow_le_pow_right₀ one_le_two (Nat.le_succ i))) _) hu.le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {M P u c s ρ : ℝ} {q : Space d}
  {H : Ω → Hamiltonian d} {b : Ω → ℝ → Space d → Space d → ℝ}

theorem contact_step (i : ℕ)
    (hM : 0 < M) (hs : 0 < s) (hu : 0 < u) (hq : ‖q‖ ≤ P) (hr : ρ < M*s)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hlocal : ∀ a, MeasurableSet[restrictionSigma H (closedBall a (2*(M*s)))]
      (contactEvent b M P (M*s) (contactSlope u i) c q a))
    (hstat : ∀ a, μ.real (contactEvent b M P (M*s) (contactSlope u i) c q a) =
      μ.real (contactEvent b M P (M*s) (contactSlope u i) c q 0))
    (hw : ∀ a, μ.real (slopeEvent b (M*s) c s q a) = μ.real (slopeEvent b (M*s) c s q 0)) :
    μ.real (contactEvent b M P (M*(64*2^i*s)) (contactSlope u (i+1)) c q 0) ≤
      coverBase d ^ (i+1) * (μ.real (contactEvent b M P (M*s) (contactSlope u i) c q 0)^2 +
        μ.real (slopeEvent b (M*s) c s q 0)) := by
  have hr' : 11*(M*s) ≤ 64*2^i*(M*s) :=
    mul_le_mul_of_nonneg_right (by
      linarith [one_le_pow₀ (n := i) (one_le_two : (1:ℝ) ≤ 2)]) (mul_pos hM hs).le
  rw [show M*(64*2^i*s) = 64*2^i*(M*s) by ring]
  have hpos : 0 ≤ contactSlope u (i+1) := by unfold contactSlope; positivity
  refine (contact_probability hM hs rfl hr' (v' := contactSlope u (i+1)) hpos
    (contactSlope_anti hu i) (contact_scale_gap hu (mul_pos hM hs) i)
    hq hr hdep hlocal hstat hw).trans ?_
  · exact mul_le_mul_of_nonneg_right (coverBase_bound d i (mul_pos hM hs))
      (add_nonneg (sq_nonneg _) measureReal_nonneg)

end
end FiniteRange.HJ
