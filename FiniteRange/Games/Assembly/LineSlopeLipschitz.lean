import FiniteRange.Games.Tilt

/-! L1/L6 and L8. The coefficient convention on the line uses the
linear terminal potential p*x, hence subtracts p times the displacement
from each immediate payoff. Both evaluations have the same uniform
slope Lipschitz constant. -/
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def lineTilt (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (p : ℝ) : Game ℤ I J :=
  (latticeGame q g).tilt (fun z : ℤ => p*(z:ℝ))

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lineTilt_reward (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (p : ℝ) (x : ℤ) (i : I) (j : J) :
    (lineTilt q g p).reward x i j=g x i j-p*(q i j:ℝ) := by
  change g x i j-(p*((x+q i j:ℤ):ℝ)-p*(x:ℝ))=_
  push_cast
  ring

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lineTilt_bound (q : I→J→ℤ) (g : ℤ→I→J→ℝ) {M D : ℝ}
    (hpay : ∀ x i j, |g x i j|≤M) (hmove : ∀ i j, |(q i j:ℝ)|≤D) (p : ℝ) (x : ℤ) (i : I) (j : J) :
    |(lineTilt q g p).reward x i j|≤M+D*|p| := by
  rw [lineTilt_reward]
  exact (abs_sub _ _).trans (by
    rw [abs_mul]
    linarith only [hpay x i j,mul_le_mul_of_nonneg_left (hmove i j) (abs_nonneg p)])

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lineTilt_reward_lipschitz (q : I→J→ℤ) (g : ℤ→I→J→ℝ) {D : ℝ}
    (hmove : ∀ i j, |(q i j:ℝ)|≤D) (p r : ℝ) (x : ℤ) (i : I) (j : J) :
    |(lineTilt q g p).reward x i j-(lineTilt q g r).reward x i j|≤D*dist p r := by
  rw [lineTilt_reward,lineTilt_reward,
    show g x i j-p*(q i j:ℝ)-(g x i j-r*(q i j:ℝ))= -(p-r)*(q i j:ℝ) by ring,
    abs_mul,abs_neg,Real.dist_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right (hmove i j) (abs_nonneg _)

theorem lineTilt_average_lipschitz (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule) {D : ℝ}
    (hmove : ∀ i j, |(q i j:ℝ)|≤D) (p r : ℝ) {n : ℕ} (hn : 0<n) (x : ℤ) :
    |(lineTilt q g p).average rule n x-(lineTilt q g r).average rule n x|≤D*dist p r :=
  (lineTilt q g p).average_perturbation (lineTilt q g r) rule
    (fun _ _ _ => rfl) (lineTilt_reward_lipschitz q g hmove p r) hn x

theorem lineTilt_discount_lipschitz (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule) {M D : ℝ}
    (hM : 0≤M) (hD : 0≤D) (hpay : ∀ x i j, |g x i j|≤M)
    (hmove : ∀ i j, |(q i j:ℝ)|≤D) (p r : ℝ) {rate : ℝ} (hr : 0<rate) (hr' : rate≤1) (x : ℤ) :
    |(lineTilt q g p).discountValue rule rate x-(lineTilt q g r).discountValue rule rate x|≤D*dist p r :=
  (lineTilt q g p).discountValue_perturbation (lineTilt q g r) rule hr hr'
    (add_nonneg hM (mul_nonneg hD (abs_nonneg p))) (add_nonneg hM (mul_nonneg hD (abs_nonneg r)))
    (mul_nonneg hD dist_nonneg) (lineTilt_bound q g hpay hmove p) (lineTilt_bound q g hpay hmove r)
    (fun _ _ _ => rfl) (lineTilt_reward_lipschitz q g hmove p r) x

end
end FiniteRange.Games
