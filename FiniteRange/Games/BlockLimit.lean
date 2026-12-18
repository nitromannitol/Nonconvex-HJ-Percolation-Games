import FiniteRange.Games.Blocks
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow

/-! H10: deterministic passage from uniform proportional-ball horizons
to the same limit for all vanishing discounts. The estimates also give a
single horizon test at a block scale proportional to reciprocal discount.
-/

namespace FiniteRange.Games

noncomputable section

/-- A convenient bound on the geometric tail, following from Bernoulli's
inequality and (1-rate)*(1+rate) ≤ 1. -/
theorem geometric_tail_le_inv {rate : ℝ} (hr : 0 ≤ rate) (hr' : rate ≤ 1) (n : ℕ) :
    (1-rate)^n ≤ 1/(1+rate*n) := by
  have hs : 0 ≤ 1-rate := sub_nonneg.mpr hr'
  have hpow : 1+(n:ℝ)*rate ≤ (1+rate)^n := one_add_mul_le_pow (by linarith) n
  have hmul : (1-rate)*(1+rate) ≤ 1 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hpow (pow_nonneg hs n)
  rw [← mul_pow] at h
  have h' := h.trans (pow_le_one₀ (mul_nonneg hs (by positivity)) hmul)
  apply (le_div_iff₀ (by positivity : 0 < 1+rate*n)).mpr
  simpa only [mul_comm rate (n:ℝ)] using h'

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- Quantitative transfer at a single block length. This form needs no
asymptotic or probabilistic assumptions, and can be applied on each sample
on the same horizon event. -/
theorem discountValue_blocks (rule : Rule) {rate : ℝ}
    (hr : 0 < rate) (hr' : rate ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    {m : ℕ} (hm : 0 < m) (k : ℕ) (h : ℝ) {eps : ℝ} (heps : 0 ≤ eps)
    (x : X) (horizon : ∀ y, dist y x ≤ D*m*k → |G.average rule m y-h| ≤ eps) :
    |G.discountValue rule rate x-h| ≤
      eps + 2*M*rate^2*(m:ℝ)^2*k + (1-rate)^(m*k)*(M+|h|) := by
  let s := 1-rate
  have hs : 0 ≤ s := sub_nonneg.mpr hr'
  have hs' : s ≤ 1 := by dsimp [s]; linarith
  have hblock := G.discount_blocks rule hr.le hr' hM hpay hD hm k h eps x horizon
  have htail := G.discountValue_tail rule hr hr' hM hpay (m*k) x
  have hmass : (1-s^m)*weightMass (s^m) k = 1-s^(m*k) := by
    have hm := weightMass_discount (1-s^m) k
    simp only [sub_sub_cancel] at hm
    rwa [pow_mul]
  have hmassle := weightMass_le_nat (pow_nonneg hs m) (pow_le_one₀ hs hs') k
  have he : (1-s^m)*eps*weightMass (s^m) k ≤ eps := by
    rw [show (1-s^m)*eps*weightMass (s^m) k =
      ((1-s^m)*weightMass (s^m) k)*eps by ring, hmass]
    nlinarith [mul_nonneg (pow_nonneg hs (m*k)) heps]
  have he' := mul_le_mul_of_nonneg_left hmassle
    (by positivity : 0 ≤ 2*M*rate^2*(m:ℝ)^2)
  have hblock' : |G.discountTrunc rule rate (m*k) x - (1-s^(m*k))*h| ≤
      eps+2*M*rate^2*(m:ℝ)^2*k := by
    change |G.discountTrunc rule rate (m*k) x - (1-s^(m*k))*h| ≤
      ((1-s^m)*eps+2*M*rate^2*(m:ℝ)^2)*weightMass (s^m) k at hblock
    nlinarith only [hblock, he, he']
  calc
    _ = |(G.discountValue rule rate x-G.discountTrunc rule rate (m*k) x) +
        (G.discountTrunc rule rate (m*k) x-(1-s^(m*k))*h) - s^(m*k)*h| := by congr 1; ring
    _ ≤ |G.discountValue rule rate x-G.discountTrunc rule rate (m*k) x| +
      |G.discountTrunc rule rate (m*k) x-(1-s^(m*k))*h| + |s^(m*k)*h| :=
      (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hs (m*k))]
      change |G.discountValue rule rate x-G.discountTrunc rule rate (m*k) x| ≤ s^(m*k)*M at htail
      nlinarith only [htail, hblock']

/-- Pick the block parameters using δ=1/j² and k=j³. The first error is
O(1/j) and the tail decays at least as fast as 1/(1+j/2). -/
theorem choose_block_parameters {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ, 0 < k ∧ 2*M*δ^2*k + 2*M/(1+δ*k/2) ≤ ε/2 := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max 1 (12*M/ε))
  have hj₁ : (1:ℝ) < j := (le_max_left _ _).trans_lt hj
  have hj₀ : (0:ℝ) < j := by linarith
  have hj' : 0 < j := by exact_mod_cast hj₀
  let δ : ℝ := 1/(j:ℝ)^2
  let k : ℕ := j^3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hk : 0 < k := Nat.pow_pos hj'
  refine ⟨δ, hδ, k, hk, ?_⟩
  have hδk : δ*(k:ℝ) = j := by
    dsimp [δ,k]
    push_cast
    field_simp <;> ring
  have hδδk : δ^2*(k:ℝ) = 1/(j:ℝ) := by
    dsimp [δ,k]
    push_cast
    field_simp <;> ring
  have hfirst : 2*M*δ^2*(k:ℝ) = 2*M/j := by
    rw [mul_assoc, hδδk]
    ring
  have hsecond : 2*M/(1+δ*k/2) ≤ 4*M/j := by
    rw [hδk]
    apply (div_le_div_iff₀ (by positivity : 0 < (1:ℝ)+j/2) hj₀).mpr
    nlinarith
  have hjM : 12*M/ε < j := (le_max_right _ _).trans_lt hj
  have hh := (div_lt_iff₀ hε).mp hjM
  have hsum : 6*M/j ≤ ε/2 := (div_le_iff₀ hj₀).mpr (by nlinarith)
  rw [hfirst]
  linarith only [hsecond, hsum, show 2*M/j + 4*M/j = 6*M/j by ring]

/-- The quantitative estimate yields uniform discounted convergence on
every proportional ball from the corresponding horizon convergence. The
center need not be zero, so the result applies on every move translate. -/
theorem discount_from_proportional_horizons (rule : Rule)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    {D : ℝ} (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (origin : X) (h : ℝ)
    (horizon : ∀ A : ℝ, 0 ≤ A → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ x, dist x origin ≤ A*n →
        |G.average rule n x-h| ≤ ε)
    (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) :
    ∃ rate₀ > 0, ∀ rate, 0 < rate → rate ≤ 1 → rate ≤ rate₀ →
      ∀ x, dist x origin ≤ A/rate → |G.discountValue rule rate x-h| ≤ ε := by
  have hh : |h| ≤ M := by
    by_contra! ht
    obtain ⟨N,hN⟩ := horizon 0 le_rfl ((|h|-M)/2) (by linarith)
    have he := hN (N+1) (Nat.le_succ _) origin (by simp)
    have hb := G.average_bound rule hpay (Nat.succ_pos N) origin
    rw [abs_sub_comm] at he
    have hs := abs_add_le (h-G.average rule (N+1) origin) (G.average rule (N+1) origin)
    rw [sub_add_cancel] at hs
    linarith
  obtain ⟨δ,hδ,k,hk,hparams⟩ := choose_block_parameters hM hε
  have hD' : 0 ≤ D :=
    (dist_nonneg (x := G.next origin (Classical.choice inferInstance)
      (Classical.choice inferInstance)) (y := origin)).trans
        (hD origin (Classical.choice inferInstance) (Classical.choice inferInstance))
  let A' := D*k + 2*A/δ
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  obtain ⟨N,hN⟩ := horizon A' hA' (ε/2) (by linarith)
  refine ⟨δ/(2*((N:ℝ)+1)), by positivity, ?_⟩
  intro rate hr hr' hrate x hx
  let m := ⌊δ/rate⌋₊
  have hmcast : (m:ℝ) ≤ δ/rate := Nat.floor_le (div_nonneg hδ.le hr.le)
  have hmUpper : rate*(m:ℝ) ≤ δ := by
    have ht := (le_div_iff₀ hr).mp hmcast
    linarith
  have hrbound := (le_div_iff₀ (by positivity : 0 < 2*((N:ℝ)+1))).mp hrate
  have hrhalf : rate ≤ δ/2 := by
    nlinarith [mul_nonneg hr.le (by positivity : 0 ≤ (N:ℝ))]
  have hmLower : δ/2 ≤ rate*(m:ℝ) := by
    have hlt := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (δ/rate))
    change δ < ((m:ℝ)+1)*rate at hlt
    nlinarith
  have hmN : N+1 ≤ m := by
    apply Nat.le_floor
    apply (le_div_iff₀ hr).mpr
    push_cast
    nlinarith
  have hm : 0 < m := (Nat.succ_pos N).trans_le hmN
  have hb : ∀ y, dist y x ≤ D*m*k → |G.average rule m y-h| ≤ ε/2 := by
    intro y hy
    apply hN m (Nat.le_of_succ_le hmN) y
    have hAterm : A/rate ≤ (2*A/δ)*(m:ℝ) := by
      apply (div_le_iff₀ hr).mpr
      calc
        A = (2*A/δ)*(δ/2) := by field_simp <;> ring
        _ ≤ (2*A/δ)*(rate*m) := mul_le_mul_of_nonneg_left hmLower (by positivity)
        _ = _ := by ring
    dsimp [A']
    nlinarith [dist_triangle y x origin]
  have hblock := G.discountValue_blocks rule hr hr' hM hpay hD hm k h
    (show 0 ≤ ε/2 by linarith) x hb
  have hsquare := pow_le_pow_left₀ (mul_nonneg hr.le (by positivity : 0 ≤ (m:ℝ))) hmUpper 2
  have herror : 2*M*rate^2*(m:ℝ)^2*k ≤ 2*M*δ^2*k := by
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ 2*M)) (by positivity : 0 ≤ (k:ℝ))
    calc
      2*M*rate^2*(m:ℝ)^2*k = (2*M*(rate*(m:ℝ))^2)*k := by ring
      _ ≤ _ := he
  have htail := geometric_tail_le_inv hr.le hr' (m*k)
  have htail' : (1-rate)^(m*k) ≤ 1/(1+δ*k/2) := by
    apply htail.trans
    apply div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < 1+δ*k/2)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmLower (by positivity : 0 ≤ (k:ℝ))]
  have htotal : (1-rate)^(m*k)*(M+|h|) ≤ 2*M/(1+δ*k/2) := by
    calc
      _ ≤ (1/(1+δ*k/2))*(2*M) :=
        mul_le_mul htail' (by linarith) (add_nonneg hM (abs_nonneg h)) (by positivity)
      _ = _ := by ring
  linarith

end Game
end
end FiniteRange.Games
