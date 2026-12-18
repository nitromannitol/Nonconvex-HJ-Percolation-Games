import FiniteRange.Games.Strategy
import Mathlib.Topology.MetricSpace.Basic

/-! ## S1, H2: deterministic comparison, dependence and age bounds -/

namespace FiniteRange.Games

noncomputable section

/-- Sum of the first n weights of a geometric progression with initial
weight one. -/
def weightMass (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + b * weightMass b n

@[simp] theorem weightMass_one (n : ℕ) : weightMass 1 n = (n : ℝ) := by
  induction n with
  | zero => simp [weightMass]
  | succ n ih => simp [weightMass, ih, add_comm]

theorem weightMass_discount (rate : ℝ) (n : ℕ) :
    rate * weightMass (1 - rate) n = 1 - (1 - rate)^n := by
  induction n with
  | zero => simp [weightMass]
  | succ n ih =>
    rw [weightMass, pow_succ]
    calc
      _ = rate + (1 - rate) * (rate * weightMass (1-rate) n) := by ring
      _ = _ := by rw [ih]; ring

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem evaluation_abs_sub_le (H : Game X I J) (rule : Rule)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {C : ℝ}
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (hpay : ∀ x i j, |G.reward x i j - H.reward x i j| ≤ C)
    (n : ℕ) (x : X) :
    |G.evaluation rule a b n x - H.evaluation rule a b n x| ≤
      a * C * weightMass b n := by
  induction n generalizing x with
  | zero => simp [weightMass]
  | succ n ih =>
    rw [evaluation_succ, evaluation_succ]
    apply matrixValue_abs_sub_le
    intro i j
    rw [← hnext x i j]
    calc
      _ = |a * (G.reward x i j - H.reward x i j) +
        b * (G.evaluation rule a b n (G.next x i j) -
          H.evaluation rule a b n (G.next x i j))| := by congr 1; ring
      _ ≤ |a * (G.reward x i j - H.reward x i j)| +
        |b * (G.evaluation rule a b n (G.next x i j) -
          H.evaluation rule a b n (G.next x i j))| := abs_add_le _ _
      _ ≤ a * C + b * (a * C * weightMass b n) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (hpay x i j) ha)
          (mul_le_mul_of_nonneg_left (ih _) hb)
      _ = _ := by rw [weightMass]; ring

theorem zero_reward_evaluation (rule : Rule) (a b : ℝ)
    (hpay : ∀ x i j, G.reward x i j = 0) (n : ℕ) (x : X) :
    G.evaluation rule a b n x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [evaluation_succ, bellman]
    simp only [hpay, ih, mul_zero, add_zero, matrixValue_const]

theorem evaluation_bound (rule : Rule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {M : ℝ} (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (n : ℕ) (x : X) :
    |G.evaluation rule a b n x| ≤ a * M * weightMass b n := by
  let H : Game X I J := ⟨fun _ _ _ => 0, G.next⟩
  have h := G.evaluation_abs_sub_le H rule ha hb (fun _ _ _ => rfl)
    (fun x i j => by simpa [H] using hpay x i j) n x
  simpa only [H.zero_reward_evaluation rule a b (fun _ _ _ => rfl), sub_zero] using h

theorem total_bound (rule : Rule) {M : ℝ} (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (n : ℕ) (x : X) : |G.total rule n x| ≤ M * (n : ℝ) := by
  simpa [total, weightMass_one] using G.evaluation_bound rule zero_le_one zero_le_one hpay n x

theorem average_perturbation (H : Game X I J) (rule : Rule) {C : ℝ}
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (hpay : ∀ x i j, |G.reward x i j - H.reward x i j| ≤ C)
    {n : ℕ} (hn : 0 < n) (x : X) :
    |G.average rule n x - H.average rule n x| ≤ C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold average
  rw [← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  simpa [total] using G.evaluation_abs_sub_le H rule zero_le_one zero_le_one hnext hpay n x

theorem discountTrunc_perturbation (H : Game X I J) (rule : Rule) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) {C : ℝ}
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (hpay : ∀ x i j, |G.reward x i j - H.reward x i j| ≤ C)
    (n : ℕ) (x : X) :
    |G.discountTrunc rule rate n x - H.discountTrunc rule rate n x| ≤
      C * (1 - (1-rate)^n) := by
  have h := G.evaluation_abs_sub_le H rule hr (sub_nonneg.mpr hr') hnext hpay n x
  unfold discountTrunc
  calc
    _ ≤ rate * C * weightMass (1 - rate) n := h
    _ = _ := by rw [show rate * C * weightMass (1-rate) n =
      C * (rate * weightMass (1-rate) n) by ring, weightMass_discount]

theorem discountTrunc_bound (rule : Rule) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) {M : ℝ}
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n : ℕ) (x : X) :
    |G.discountTrunc rule rate n x| ≤ M * (1 - (1-rate)^n) := by
  unfold discountTrunc
  calc
    _ ≤ rate * M * weightMass (1-rate) n :=
      G.evaluation_bound rule hr (sub_nonneg.mpr hr') hpay n x
    _ = _ := by rw [show rate * M * weightMass (1-rate) n =
      M * (rate * weightMass (1-rate) n) by ring, weightMass_discount]

theorem iterate_abs_sub_le (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    {f g : X → ℝ} {C : ℝ} (h : ∀ x, |f x - g x| ≤ C) (n : ℕ) (x : X) :
    |(G.bellman rule a b)^[n] f x - (G.bellman rule a b)^[n] g x| ≤ b^n * C := by
  induction n generalizing x with
  | zero => simpa using h x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show b^(n+1)*C = b*(b^n*C) by rw [pow_succ]; ring]
    apply G.bellman_abs_sub_le rule a b hb
    intro i j
    exact ih (G.next x i j)

theorem evaluation_add (rule : Rule) (a b : ℝ) (n m : ℕ) :
    G.evaluation rule a b (n + m) =
      (G.bellman rule a b)^[n] (G.evaluation rule a b m) := by
  rw [evaluation_iterate, evaluation_iterate, Function.iterate_add_apply]

theorem total_age_bound (rule : Rule) {M : ℝ}
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n m : ℕ) (x : X) :
    |G.total rule (n+m) x - G.total rule n x| ≤ M * (m : ℝ) := by
  unfold total
  rw [evaluation_add, evaluation_iterate G rule 1 1 n]
  simpa using G.iterate_abs_sub_le rule 1 1 zero_le_one
    (f := G.evaluation rule 1 1 m) (g := fun _ => 0)
    (fun y => by simpa [total] using G.total_bound rule hpay m y) n x

theorem average_age_bound (rule : Rule) {M : ℝ}
    (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    {n : ℕ} (hn : 0 < n) (m : ℕ) (x : X) :
    |G.average rule (n+m) x - G.average rule n x| ≤
      2 * M * (m : ℝ) / (n+m : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : (0 : ℝ) < n + m := by positivity
  unfold average
  push_cast
  rw [show G.total rule (n+m) x / ((n:ℝ)+m) - G.total rule n x / (n:ℝ) =
      (G.total rule (n+m) x - G.total rule n x) / ((n:ℝ)+m) -
      G.total rule n x / (n:ℝ) * (m:ℝ) / ((n:ℝ)+m) by field_simp; ring]
  calc
    _ ≤ |(G.total rule (n+m) x - G.total rule n x) / ((n:ℝ)+m)| +
      |G.total rule n x / (n:ℝ) * (m:ℝ) / ((n:ℝ)+m)| := abs_sub _ _
    _ ≤ M * (m:ℝ) / ((n:ℝ)+m) + M * (m:ℝ) / ((n:ℝ)+m) := by
      simp only [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)),
        abs_of_pos hn', abs_of_pos hnm]
      apply add_le_add
      · exact div_le_div_of_nonneg_right (G.total_age_bound rule hpay n m x) hnm.le
      · apply div_le_div_of_nonneg_right _ hnm.le
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_iff₀ hn').mpr (G.total_bound rule hpay n x)
    _ = _ := by ring

/-- Finite propagation in any metric space with moves of length at most D.
Only terminal values on the reachable ball can affect the comparison. -/
theorem iterate_local_le [PseudoMetricSpace X] (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {f g : X → ℝ} (n : ℕ) (x : X)
    (h : ∀ y, dist y x ≤ D * n → f y ≤ g y) :
    (G.bellman rule a b)^[n] f x ≤ (G.bellman rule a b)^[n] g x := by
  induction n generalizing x with
  | zero =>
    simpa using h x (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    apply matrixValue_mono
    intro i j
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hb
    apply ih
    intro y hy
    apply h
    have htriangle := dist_triangle y (G.next x i j) x
    push_cast
    linarith [hD x i j]

theorem iterate_add_const (rule : Rule) (a b : ℝ) (f : X → ℝ) (c : ℝ)
    (n : ℕ) (x : X) :
    (G.bellman rule a b)^[n] (fun y => f y + c) x =
      (G.bellman rule a b)^[n] f x + b^n * c := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih,
      G.bellman_add_const, pow_succ]
    ring

end Game
end
end FiniteRange.Games
