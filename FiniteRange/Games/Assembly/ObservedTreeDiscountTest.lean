import FiniteRange.Games.Assembly.ObservedTreeBlocks
import FiniteRange.Games.Assembly.DiscountRate

/-! O3. Single deterministic block test for the actual observed-tree
discount, with parameters uniform over bounded rewards and displacements. -/
open Filter
namespace FiniteRange.Games
noncomputable section
variable {X L : Type*} [AddCommGroup X] [PseudoMetricSpace X]

theorem observed_tree_discount_test_parameters {M D A ε : ℝ}
    (hM : 0≤M) (hD : 0≤D) (hA : 0≤A) (hε : 0<ε) :
    ∃ δ A' : ℝ, 0<δ ∧ 0≤A' ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (tree : TurnTree L) (q : L→X) (g : X→L→ℝ) (origin : X) (h : ℝ),
        |h|≤M →
        (∀ x l, |g x l|≤M) →
        (∀ x l, dist (x+q l) x≤D) →
        (∀ x, dist x origin≤A'*(⌊δ*t⌋₊:ℝ) →
          |tree.total q g ⌊δ*t⌋₊ x/(⌊δ*t⌋₊:ℕ)-h|≤ε/2) →
        ∀ x, dist x origin≤A*t → |tree.discountValue q g (1/t) x-h|≤ε := by
  obtain ⟨δ,hδ,k,hk,hparams⟩ := Game.choose_block_parameters hM hε
  let A' := D*k+2*A/δ
  refine ⟨δ,A',hδ,by dsimp [A']; positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2/δ))] with t ht tree q g origin h hh hpay hmove hhor x hx
  have ht1 : 1≤t := (le_max_left _ _).trans ht
  have ht0 : 0<t := zero_lt_one.trans_le ht1
  have ht2 : 2/δ≤t := (le_max_right _ _).trans ht
  let m := ⌊δ*t⌋₊
  have hm₁ : (m:ℝ)≤δ*t := Nat.floor_le (by positivity)
  have hm₂ : δ*t/2≤(m:ℝ) := by
    linarith only [(div_le_iff₀ hδ).mp ht2,show δ*t<(m:ℝ)+1 from Nat.lt_floor_add_one _]
  have hm : 0<m := by exact_mod_cast (show 0<(m:ℝ) from (by positivity : 0<δ*t/2).trans_le hm₂)
  let rate := 1/t
  have hr : 0<rate := by dsimp [rate]; positivity
  have hr' : rate≤1 := (one_div_le_one_div_of_le zero_lt_one ht1).trans_eq (by norm_num)
  have hmrate₁ : rate*(m:ℝ)≤δ := by
    dsimp [rate]; rw [one_div,mul_comm,← div_eq_mul_inv,div_le_iff₀ ht0]
    exact hm₁
  have hmrate₂ : δ/2≤rate*(m:ℝ) := by
    dsimp [rate]; rw [one_div,mul_comm,← div_eq_mul_inv,le_div_iff₀ ht0]
    linarith only [hm₂]
  have hx' : dist x origin≤(2*A/δ)*(m:ℝ) := by
    have h := mul_le_mul_of_nonneg_left hm₂ (show 0≤2*A/δ by positivity)
    have he : 2*A/δ*(δ*t/2)=A*t := by field_simp
    rw [he] at h
    exact hx.trans h
  have hb : ∀ y, dist y x≤D*m*k → |tree.total q g m y/m-h|≤ε/2 := by
    intro y hy
    apply hhor y
    have htri := dist_triangle y x origin
    dsimp [A']
    nlinarith only [htri,hy,hx']
  have hblock := tree.discountValue_blocks q g hr hr' hM hpay hD hmove hm k h
    (show 0≤ε/2 by linarith only [hε]) x hb
  have hsq := pow_le_pow_left₀ (mul_nonneg hr.le (Nat.cast_nonneg _)) hmrate₁ 2
  have herr : 2*M*rate^2*(m:ℝ)^2*k≤2*M*δ^2*k := by
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (show 0≤2*M by positivity)) (Nat.cast_nonneg (α:=ℝ) k)
    nlinarith only [he]
  have ht' : (1-rate)^(m*k)≤1/(1+δ*k/2) := by
    apply (geometric_tail_le_inv hr.le hr' (m*k)).trans
    apply div_le_div_of_nonneg_left zero_le_one (by positivity : 0<1+δ*k/2)
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hmrate₂ (Nat.cast_nonneg (α:=ℝ) k)]
  have htail : (1-rate)^(m*k)*(M+|h|)≤2*M/(1+δ*k/2) := by
    calc
      _ ≤ (1/(1+δ*k/2))*(2*M) :=
        mul_le_mul ht' (by linarith only [hh]) (add_nonneg hM (abs_nonneg h)) (by positivity)
      _ = _ := by ring
  change |tree.discountValue q g rate x-h|≤ε
  linarith only [hblock,herr,htail,hparams]

end
end FiniteRange.Games
