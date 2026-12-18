import FiniteRange.Games.Discount

/-! ## H10: block comparison between horizon and discounted evaluations -/

namespace FiniteRange.Games

noncomputable section

theorem weightMass_nonnegative {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ weightMass b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg zero_le_one (mul_nonneg hb ih)

theorem weightMass_le_nat {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (n : ℕ) :
    weightMass b n ≤ (n:ℝ) := by
  induction n with
  | zero => simp [weightMass]
  | succ n ih =>
    rw [weightMass, Nat.cast_succ]
    have hm := mul_le_mul_of_nonneg_right hb' (weightMass_nonnegative hb n)
    linarith

theorem discountMass_error {rate : ℝ} (hr : 0 ≤ rate) (hr' : rate ≤ 1) (n : ℕ) :
    0 ≤ rate*n - (1-(1-rate)^n) ∧ rate*n - (1-(1-rate)^n) ≤ rate^2*(n:ℝ)^2 := by
  have hb : 0 ≤ 1-rate := sub_nonneg.mpr hr'
  have hb' : 1-rate ≤ 1 := by linarith
  have hmass := mul_le_mul_of_nonneg_left (weightMass_le_nat hb hb' n) hr
  rw [weightMass_discount] at hmass
  refine ⟨sub_nonneg.mpr hmass, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_left (weightMass_le_nat hb hb' n) hr
    rw [weightMass_discount] at hm
    have hm' := mul_le_mul_of_nonneg_left hm hr
    have hi := ih hm
    push_cast
    rw [pow_succ]
    nlinarith [mul_nonneg (sq_nonneg rate) (by positivity : 0 ≤ (n:ℝ))]

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem evaluation_scale (rule : Rule) (a b : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (n : ℕ) (x : X) :
    G.evaluation rule (s*a) b n x = s * G.evaluation rule a b n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evaluation_succ, evaluation_succ, funext ih]
    unfold bellman
    have hm := matrixValue_affine rule s 0 hs
      (fun i j => a * G.reward x i j + b * G.evaluation rule a b n (G.next x i j))
    simp only [add_zero] at hm
    convert hm using 2 <;> funext i j <;> ring

theorem discountTrunc_total_error (rule : Rule) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (n : ℕ) (x : X) :
    |G.discountTrunc rule rate n x - rate * G.total rule n x| ≤ M*rate^2*(n:ℝ)^2 := by
  have hs : 0 ≤ 1-rate := sub_nonneg.mpr hr'
  have hs' : 1-rate ≤ 1 := by linarith
  rw [← show G.evaluation rule rate 1 n x = rate * G.total rule n x by
    simpa only [mul_one, total] using G.evaluation_scale rule 1 1 hr n x]
  unfold discountTrunc
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evaluation_succ, evaluation_succ]
    apply matrixValue_abs_sub_le
    intro i j
    let y := G.next x i j
    change |rate * G.reward x i j + (1-rate) * G.evaluation rule rate (1-rate) n y -
      (rate * G.reward x i j + 1 * G.evaluation rule rate 1 n y)| ≤ _
    rw [show rate * G.reward x i j + (1-rate)*G.evaluation rule rate (1-rate) n y -
      (rate * G.reward x i j + 1*G.evaluation rule rate 1 n y) =
      (G.evaluation rule rate (1-rate) n y - G.evaluation rule rate 1 n y) -
        rate*G.evaluation rule rate (1-rate) n y by ring]
    have hbnd : |G.evaluation rule rate (1-rate) n y| ≤ rate*M*(n:ℝ) :=
      (G.evaluation_bound rule hr hs hpay n y).trans
        (mul_le_mul_of_nonneg_left (weightMass_le_nat hs hs' n) (mul_nonneg hr hM))
    calc
      _ ≤ |G.evaluation rule rate (1-rate) n y - G.evaluation rule rate 1 n y| +
        |rate*G.evaluation rule rate (1-rate) n y| := abs_sub _ _
      _ ≤ M*rate^2*(n:ℝ)^2 + rate*(rate*M*n) := by
        rw [abs_mul, abs_of_nonneg hr]
        exact add_le_add (ih y) (mul_le_mul_of_nonneg_left hbnd hr)
      _ ≤ _ := by
        push_cast
        have hn : 0 ≤ (n:ℝ) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg rate)) hn, mul_nonneg hM (sq_nonneg rate)]

theorem average_bound (rule : Rule) {M : ℝ} (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    {n : ℕ} (hn : 0 < n) (x : X) : |G.average rule n x| ≤ M := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold average
  rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
  exact G.total_bound rule hpay n x

/-- Replacing the weights within one block by their common mean produces an
error of order M*(λ*m)^2. Both estimates compare actual minimax values. -/
theorem discountTrunc_average_error (rule : Rule) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) {m : ℕ} (hm : 0 < m) (x : X) :
    |G.discountTrunc rule rate m x - (1-(1-rate)^m)*G.average rule m x| ≤
      2*M*rate^2*(m:ℝ)^2 := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hscale : rate * G.total rule m x = (rate*m)*G.average rule m x := by
    unfold average
    field_simp
  have hmass := discountMass_error hr hr' m
  calc
    _ = |(G.discountTrunc rule rate m x - rate * G.total rule m x) +
      (rate*m-(1-(1-rate)^m))*G.average rule m x| := by rw [hscale]; congr 1; ring
    _ ≤ |G.discountTrunc rule rate m x - rate*G.total rule m x| +
      |(rate*m-(1-(1-rate)^m))*G.average rule m x| := abs_add_le _ _
    _ ≤ M*rate^2*(m:ℝ)^2 + rate^2*(m:ℝ)^2*M := by
      rw [abs_mul, abs_of_nonneg hmass.1]
      apply add_le_add (G.discountTrunc_total_error rule hr hr' hM hpay m x)
      exact mul_le_mul hmass.2 (G.average_bound rule hpay hm x) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- The contraction is local on the terminal dependence ball, with factor
b^n on the error there. -/
theorem iterate_local_abs_sub_le [PseudoMetricSpace X] (rule : Rule) (a b : ℝ)
    (hb : 0 ≤ b) {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {f g : X → ℝ} {C : ℝ} (n : ℕ) (x : X)
    (h : ∀ y, dist y x ≤ D*n → |f y-g y| ≤ C) :
    |(G.bellman rule a b)^[n] f x - (G.bellman rule a b)^[n] g x| ≤ b^n*C := by
  induction n generalizing x with
  | zero => simpa using h x (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show b^(n+1)*C = b*(b^n*C) by rw [pow_succ]; ring]
    apply G.bellman_abs_sub_le rule a b hb
    intro i j
    apply ih
    intro y hy
    apply h
    push_cast
    linarith [dist_triangle y (G.next x i j) x, hD x i j]

/-- A deterministic block estimate for a finite discount. The hypothesis
only concerns the normalized horizon of the common block length on the
larger box reached by the blocks. -/
theorem discount_blocks [PseudoMetricSpace X] (rule : Rule) {rate : ℝ}
    (hr : 0 ≤ rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {m : ℕ} (hm : 0 < m) (k : ℕ) (h eps : ℝ) (x : X)
    (horizon : ∀ y, dist y x ≤ D*m*k → |G.average rule m y-h| ≤ eps) :
    |G.discountTrunc rule rate (m*k) x - (1-(1-rate)^(m*k))*h| ≤
      ((1-(1-rate)^m)*eps + 2*M*rate^2*(m:ℝ)^2) * weightMass ((1-rate)^m) k := by
  let s := 1-rate
  let β := 1-s^m
  let C := β*eps + 2*M*rate^2*(m:ℝ)^2
  have hs : 0 ≤ s := sub_nonneg.mpr hr'
  have hs' : s ≤ 1 := by dsimp [s]; linarith
  have hβ : 0 ≤ β := sub_nonneg.mpr (pow_le_one₀ hs hs')
  induction k generalizing x with
  | zero => simp [weightMass, discountTrunc]
  | succ k ih =>
    have hblock : |G.discountTrunc rule rate m x - β*h| ≤ C := by
      calc
        _ = |(G.discountTrunc rule rate m x - β*G.average rule m x) +
          β*(G.average rule m x-h)| := by congr 1; ring
        _ ≤ |G.discountTrunc rule rate m x - β*G.average rule m x| +
          |β*(G.average rule m x-h)| := abs_add_le _ _
        _ ≤ 2*M*rate^2*(m:ℝ)^2 + β*eps := by
          rw [abs_mul, abs_of_nonneg hβ]
          apply add_le_add (G.discountTrunc_average_error rule hr hr' hM hpay hm x)
          apply mul_le_mul_of_nonneg_left _ hβ
          apply horizon
          have hD' := (dist_nonneg (x := G.next x (Classical.choice inferInstance)
            (Classical.choice inferInstance)) (y := x)).trans
              (hD x (Classical.choice inferInstance) (Classical.choice inferInstance))
          simp
          positivity
        _ = C := by dsimp [C]; ring
    have htail : ∀ y, dist y x ≤ D*m →
        |G.discountTrunc rule rate (m*k) y - (1-s^(m*k))*h| ≤ C*weightMass (s^m) k := by
      intro y hy
      apply ih
      intro z hz
      apply horizon
      push_cast
      nlinarith [dist_triangle z y x]
    have hcontract := G.iterate_local_abs_sub_le rule rate s hs hD
      (f := G.discountTrunc rule rate (m*k)) (g := fun _ => (1-s^(m*k))*h) m x htail
    have hconst : (G.bellman rule rate s)^[m] (fun _ => (1-s^(m*k))*h) x =
        G.discountTrunc rule rate m x + s^m*((1-s^(m*k))*h) := by
      have hh := G.iterate_add_const rule rate s (fun _ => 0) ((1-s^(m*k))*h) m x
      simp only [zero_add] at hh
      rwa [← G.evaluation_iterate] at hh
    have hadd : (G.bellman rule rate s)^[m] (G.discountTrunc rule rate (m*k)) =
        G.discountTrunc rule rate (m+m*k) := (G.evaluation_add rule rate s m (m*k)).symm
    rw [hadd, hconst] at hcontract
    change |G.discountTrunc rule rate (m+m*k) x -
      (G.discountTrunc rule rate m x + s^m*((1-s^(m*k))*h))| ≤ _ at hcontract
    rw [Nat.mul_succ, Nat.add_comm (m*k) m, pow_add]
    change |G.discountTrunc rule rate (m+m*k) x - (1-s^m*s^(m*k))*h| ≤
      C*weightMass (s^m) (k+1)
    calc
      _ = |(G.discountTrunc rule rate (m+m*k) x -
        (G.discountTrunc rule rate m x + s^m*((1-s^(m*k))*h))) +
        (G.discountTrunc rule rate m x-β*h)| := by dsimp [β]; congr 1; ring
      _ ≤ s^m*(C*weightMass (s^m) k) + C :=
        (abs_add_le _ _).trans (add_le_add hcontract hblock)
      _ = _ := by rw [weightMass]; ring

end Game
end
end FiniteRange.Games
