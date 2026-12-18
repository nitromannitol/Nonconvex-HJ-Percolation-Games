import FiniteRange.Shared.GameScale

/-! Deterministic errors of both evaluations at a common scale in Games C5. -/
namespace FiniteRange.Games.Counterexample
noncomputable section
variable {Z : Type*} [AddCommGroup Z] {u : Bool → Z} {ω : BondField Z}
  {x : Z} {l n b t : ℕ}

def evaluate {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (G : Game Z I J) (rule : Rule) (n : ℕ) (x : Z) : Bool → ℝ
  | false => G.average rule n x
  | true => G.discountValue rule (1/(n:ℝ)) x

theorem encounter_prefix (h : EncounterWithin u (fun y => HasDescent u ω y b) x t)
    {m : ℕ} (hm : m ≤ b) :
    EncounterWithin u (fun y => HasDescent u ω y m) x t := by
  induction t generalizing x with
  | zero => exact HasDescent.prefix u ω hm h
  | succ t ih =>
    rw [EncounterWithin] at h ⊢
    exact h.imp (HasDescent.prefix u ω hm) (fun he i => ih (he i))

theorem encounter_average (hn : 0 < n) (hnb : n ≤ b)
    (h : EncounterWithin u (fun y => HasDescent u ω y b) x t) (rule : Rule) :
    1-(t:ℝ)/n ≤ (game u ω).average rule n x := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  by_cases ht : t ≤ n
  · have he := encounter_total_lower u ω rule t (n-t) x (encounter_prefix h (by omega))
    rw [Nat.add_sub_of_le ht,Nat.cast_sub ht] at he
    unfold Game.average
    rw [le_div_iff₀ hn',sub_mul,div_mul_cancel₀ _ hn'.ne',one_mul]
    exact he
  have h₁ : 1 ≤ (t:ℝ)/n := by
    rw [le_div_iff₀ hn',one_mul]
    exact_mod_cast le_of_not_ge ht
  linarith [(average_range u ω rule hn x).1]

theorem rate_le_one (hn : 0 < n) : 1/(n:ℝ) ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hn

theorem long_error (hl : 2 < l) (hn : 0 < n) (ht : l*t ≤ 3*n)
    (hb : (l-1)*n ≤ b) (hnb : n ≤ b)
    (h : EncounterWithin u (fun y => HasDescent u ω y b) x t) (rule : Rule) (e : Bool) :
    |evaluate (game u ω) rule n x e - 1| ≤ 4/(l:ℝ) := by
  have h₁ : 3/(l:ℝ) ≤ 4/l := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h₂ : (0:ℝ) ≤ 4/l := by positivity
  cases e with
  | false =>
    rw [evaluate,abs_le]
    constructor <;> linarith [encounter_average hn hnb h rule,
      search_fraction hl hn ht,(average_range u ω rule hn x).2]
  | true =>
    have hr : 0 < 1/(n:ℝ) := by positivity
    have he := (discount_search hl hn ht hb).trans
      (encounter_discount_lower u ω rule hr (rate_le_one hn) t b x h)
    rw [evaluate,abs_le]
    constructor <;> linarith [(discount_range u ω rule hr (rate_le_one hn) x).2]

theorem short_error (hl : 2 < l) (hn : 0 < n) (ht : l*t ≤ 3*n)
    (hb : (l-1)*n ≤ b) (rule : Rule)
    (ha : (game u ω).total rule n x ≤ ((n:ℝ)+t)/2)
    (hd : (game u ω).discountValue rule (1/(n:ℝ)) x ≤
      1/2 + 1/(n:ℝ)*t/2 + (1-1/(n:ℝ))^b/2) (e : Bool) :
    |evaluate (game u ω) rule n x e - 1/2| ≤ 4/(l:ℝ) := by
  have h₁ : (3/(l:ℝ)+1/l)/2 ≤ 4/l := by
    have : (0:ℝ) ≤ 1/l := by positivity
    linarith [show (4:ℝ)/l = 4*(1/l) by ring,show (3:ℝ)/l = 3*(1/l) by ring]
  have h₂ : (0:ℝ) ≤ 4/l := by positivity
  have ht' := search_fraction hl hn ht
  cases e with
  | false =>
    have he : (game u ω).average rule n x ≤ 1/2+(t:ℝ)/n/2 := by
      unfold Game.average
      rw [div_le_iff₀ (by positivity),add_mul,div_mul_eq_mul_div ((t:ℝ)/n),div_mul_cancel₀ _ (by positivity)]
      linarith
    rw [evaluate,abs_le]
    constructor <;> linarith [(average_range u ω rule hn x).1,show (0:ℝ) ≤ 1/l by positivity]
  | true =>
    have hr : 0 < 1/(n:ℝ) := by positivity
    rw [div_mul_eq_mul_div,one_mul] at hd
    rw [evaluate,abs_le]
    constructor <;> linarith [(discount_range u ω rule hr (rate_le_one hn) x).1,
      discount_remainder hl hn hb]

end
end FiniteRange.Games.Counterexample
