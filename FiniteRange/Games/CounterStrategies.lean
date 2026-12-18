import FiniteRange.Games.Counterexample

/-! ## C2: the long-descent and confined-search comparisons -/

open Filter Topology
namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem evaluation_nonneg (rule : Rule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpay : ∀ x i j, 0 ≤ G.reward x i j) (n : ℕ) (x : X) :
    0 ≤ G.evaluation rule a b n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evaluation_succ, bellman, ← matrixValue_const (I := I) (J := J) rule 0]
    apply matrixValue_mono
    intro i j
    exact add_nonneg (mul_nonneg ha (hpay x i j)) (mul_nonneg hb (ih _))

theorem evaluation_mono_age (rule : Rule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpay : ∀ x i j, 0 ≤ G.reward x i j) (x : X) :
    Monotone (fun n => G.evaluation rule a b n x) := by
  have hstep (n : ℕ) (y : X) : G.evaluation rule a b n y ≤ G.evaluation rule a b (n+1) y := by
    induction n generalizing y with
    | zero => exact G.evaluation_nonneg rule ha hb hpay 1 y
    | succ n ih =>
      rw [evaluation_succ, evaluation_succ]
      exact G.bellman_mono rule a b hb ih y
  exact monotone_nat_of_le_succ (fun n => hstep n x)

end Game

namespace Counterexample

variable {X : Type*} [AddCommGroup X]

/-- Existence of an open downward path of the stated length. -/
def HasDescent (u : Bool → X) (openBond : X → Bool → Bool) : X → ℕ → Prop
  | _, 0 => True
  | x, n+1 => ∃ i, openBond x i = true ∧ HasDescent u openBond (x-u i) n

theorem HasDescent.prefix (u : Bool → X) (openBond : X → Bool → Bool)
    {n m : ℕ} (hm : m ≤ n) {x : X} (h : HasDescent u openBond x n) :
    HasDescent u openBond x m := by
  induction m generalizing n x with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨i, hi, hrest⟩ := h
      exact ⟨i, hi, ih (Nat.le_of_succ_le_succ hm) hrest⟩

/-- An open descent of length n gives the full unit payment for n turns.
Min may traverse the current edge or stay, preserving enough remaining
open edges in either case. This proof uses a row bound valid in every rule. -/
theorem descent_lower (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) {a b : ℝ} (hb : 0 ≤ b) (n : ℕ) (x : X)
    (hpath : HasDescent u openBond x n) :
    a * weightMass b n ≤ (game u openBond).evaluation rule a b n x := by
  induction n generalizing x with
  | zero => simp [weightMass]
  | succ n ih =>
    obtain ⟨i, hi, hrest⟩ := hpath
    have hshort := HasDescent.prefix u openBond (Nat.le_succ n) (x := x) ⟨i, hi, hrest⟩
    rw [Game.evaluation_succ, Game.bellman, weightMass]
    apply le_trans _ (row_le_matrixValue rule _ (.descend i))
    apply le_finiteMin
    intro j
    cases he : j.reply i with
    | false =>
      change a * (1 + b * weightMass b n) ≤
        a * payment openBond x (.descend i) j +
          b * (game u openBond).evaluation rule a b n (x + displacement u (.descend i) j)
      simp only [payment, displacement, he, Bool.false_eq_true, if_false, mul_one, ← sub_eq_add_neg]
      calc
        _ = a + b * (a * weightMass b n) := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (ih _ hrest) hb) _
    | true =>
      change a * (1 + b * weightMass b n) ≤
        a * payment openBond x (.descend i) j +
          b * (game u openBond).evaluation rule a b n (x + displacement u (.descend i) j)
      simp only [payment, displacement, he, hi, if_true, mul_one, add_zero]
      calc
        _ = a + b * (a * weightMass b n) := by ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (ih _ hshort) hb) _

/-- Every upward search path meets a specified target in at most n turns.
This recursive predicate includes paths that hit the target early. -/
def EncounterWithin (u : Bool → X) (goal : X → Prop) : X → ℕ → Prop
  | x, 0 => goal x
  | x, n+1 => goal x ∨ ∀ i, EncounterWithin u goal (x+u i) n

theorem weightMass_nonneg {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    0 ≤ weightMass b n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg zero_le_one (mul_nonneg hb ih)

/-- Search at most τ turns, then collect k unit payments. If a path is found
early, nonnegative payments and a continuation weight at most one ensure
at least as much as the latest possible encounter. -/
theorem encounter_lower (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (τ k : ℕ) (x : X)
    (h : EncounterWithin u (fun y => HasDescent u openBond y k) x τ) :
    b^τ * (a * weightMass b k) ≤ (game u openBond).evaluation rule a b (τ+k) x := by
  have hnonneg := fun y i j => (payment_bounds openBond y i j).1
  have hhit (t : ℕ) (y : X) (hg : HasDescent u openBond y k) :
      b^t * (a * weightMass b k) ≤ (game u openBond).evaluation rule a b (t+k) y := by
    calc
      _ ≤ 1 * (a * weightMass b k) :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hb hb') (mul_nonneg ha (weightMass_nonneg hb k))
      _ = a * weightMass b k := one_mul _
      _ ≤ (game u openBond).evaluation rule a b k y := descent_lower u openBond rule hb k y hg
      _ ≤ _ := (game u openBond).evaluation_mono_age rule ha hb hnonneg y (Nat.le_add_left k t)
  induction τ generalizing x with
  | zero => exact hhit 0 x h
  | succ τ ih =>
    rcases h with hg | hg
    · exact hhit (τ+1) x hg
    · rw [Nat.succ_add, Game.evaluation_succ, Game.bellman, pow_succ]
      apply le_trans _ (row_le_matrixValue rule _ Row.search)
      apply le_finiteMin
      intro j
      change b^τ * b * (a * weightMass b k) ≤
        a * 0 + b * (game u openBond).evaluation rule a b (τ+k) (x+u j.1)
      rw [mul_zero, zero_add, show b^τ * b * (a * weightMass b k) =
        b * (b^τ * (a * weightMass b k)) by ring]
      exact mul_le_mul_of_nonneg_left (ih _ (hg j.1)) hb

/-- Long-descent estimate for horizon τ+k. -/
theorem encounter_total_lower (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) (τ k : ℕ) (x : X)
    (h : EncounterWithin u (fun y => HasDescent u openBond y k) x τ) :
    (k : ℝ) ≤ (game u openBond).total rule (τ+k) x := by
  simpa only [Game.total, one_pow, one_mul, weightMass_one] using
    encounter_lower u openBond rule zero_le_one zero_le_one le_rfl τ k x h

/-- Long-descent estimate for the infinite normalized discount. -/
theorem encounter_discount_lower (u : Bool → X) (openBond : X → Bool → Bool)
    (rule : Rule) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1)
    (τ k : ℕ) (x : X)
    (h : EncounterWithin u (fun y => HasDescent u openBond y k) x τ) :
    (1-rate)^τ * (1-(1-rate)^k) ≤ (game u openBond).discountValue rule rate x := by
  have ht := encounter_lower u openBond rule hr.le (sub_nonneg.mpr hr') (by linarith : 1-rate ≤ 1) τ k x h
  rw [weightMass_discount] at ht
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((game u openBond).discount_tendsto rule hr hr'
      zero_le_one (reward_abs_le_one u openBond) x)
  filter_upwards [eventually_ge_atTop (τ+k)] with n hn
  exact ht.trans ((game u openBond).evaluation_mono_age rule hr.le (sub_nonneg.mpr hr')
    (fun y i j => (payment_bounds openBond y i j).1) x hn)

/-- A legal positional column inside the descendant region. It permits all
open descents, rejects closed descents, and chooses an upward step inside
the region. In particular every play satisfies the one-turn height identity. -/
theorem safe_column (u : Bool → X) (openBond : X → Bool → Bool)
    (height : X →+ ℝ) (hu : ∀ i, height (u i) = 1)
    (B : X → Prop) (x : X) (hx : B x)
    (hdown : ∀ i, openBond x i = true → B (x-u i))
    (hsearch : ∃ i, B (x+u i)) :
    ∃ j : Column, ∀ i : Row,
      B ((game u openBond).next x i j) ∧
      height ((game u openBond).next x i j) ≤ height x+1 ∧
      2 * (game u openBond).reward x i j =
        1 + height x - height ((game u openBond).next x i j) := by
  obtain ⟨s, hs⟩ := hsearch
  let j : Column := (s, !openBond x true, !openBond x false)
  have hj (i : Bool) : j.reply i = !openBond x i := by cases i <;> rfl
  refine ⟨j, ?_⟩
  intro i
  cases i with
  | hold =>
    change B (x+0) ∧ height (x+0) ≤ height x+1 ∧ 2*(1/2) = 1+height x-height (x+0)
    rw [add_zero]
    exact ⟨hx, by linarith, by ring⟩
  | search =>
    change B (x+u s) ∧ height (x+u s) ≤ height x+1 ∧ 2*0 = 1+height x-height (x+u s)
    rw [map_add, hu]
    exact ⟨hs, le_rfl, by ring⟩
  | descend i =>
    change B (x + displacement u (.descend i) j) ∧
      height (x + displacement u (.descend i) j) ≤ height x+1 ∧
      2 * payment openBond x (.descend i) j = 1+height x-height (x + displacement u (.descend i) j)
    cases h : openBond x i with
    | false =>
      simp only [payment, displacement, hj, h, Bool.not_false, if_true, Bool.false_eq_true,
        if_false, add_zero]
      exact ⟨hx, by linarith, by ring⟩
    | true =>
      simp only [payment, displacement, hj, h, Bool.not_true, Bool.false_eq_true,
        if_false, ← sub_eq_add_neg, map_sub, hu]
      exact ⟨hdown i h, by linarith, by ring⟩

/-- For n turns the safe column keeps the game in B. If its height cannot
fall below -A, the identity bounds the total by (n+height(x)+A)/2. -/
theorem confined_total_upper (u : Bool → X) (openBond : X → Bool → Bool)
    (height : X →+ ℝ) (hu : ∀ i, height (u i) = 1) (B : X → Prop) (A cap : ℝ)
    (hbelow : ∀ x, B x → -A ≤ height x)
    (hdown : ∀ x i, B x → openBond x i = true → B (x-u i))
    (hsearch : ∀ x, B x → height x < cap → ∃ i, B (x+u i))
    (rule : Rule) (n : ℕ) (x : X) (hx : B x) (hcap : height x+n ≤ cap) :
    (game u openBond).total rule n x ≤ ((n:ℝ)+height x+A)/2 := by
  induction n generalizing x with
  | zero =>
    change 0 ≤ _
    push_cast
    linarith [hbelow x hx]
  | succ n ih =>
    have hcap' : height x < cap := by push_cast at hcap; linarith
    obtain ⟨j, hj⟩ := safe_column u openBond height hu B x hx
      (fun i => hdown x i hx) (hsearch x hx hcap')
    unfold Game.total at *
    rw [Game.evaluation_succ, Game.bellman]
    apply le_trans (matrixValue_le_column rule _ j)
    apply finiteMax_le
    intro i
    obtain ⟨hnext, hheight, hpay⟩ := hj i
    have hncap : height ((game u openBond).next x i j)+n ≤ cap := by
      push_cast at hcap ⊢
      linarith
    have htail := ih _ hnext hncap
    simp only [one_mul]
    push_cast
    linarith

/-- The corresponding discounted prefix estimate uses the same columns.
The potential term costs at most λ times the available height decrease. -/
theorem confined_discountTrunc_upper (u : Bool → X) (openBond : X → Bool → Bool)
    (height : X →+ ℝ) (hu : ∀ i, height (u i) = 1) (B : X → Prop) (A cap : ℝ)
    (hbelow : ∀ x, B x → -A ≤ height x)
    (hdown : ∀ x i, B x → openBond x i = true → B (x-u i))
    (hsearch : ∀ x, B x → height x < cap → ∃ i, B (x+u i))
    (rule : Rule) {rate : ℝ} (hr : 0 ≤ rate) (hr' : rate ≤ 1)
    (n : ℕ) (x : X) (hx : B x) (hcap : height x+n ≤ cap) :
    (game u openBond).discountTrunc rule rate n x ≤
      (1-(1-rate)^n)/2 + rate*(height x+A)/2 := by
  induction n generalizing x with
  | zero =>
    simp only [Game.discountTrunc, Game.evaluation_zero, pow_zero, sub_self, zero_div, zero_add]
    exact div_nonneg (mul_nonneg hr (by linarith [hbelow x hx])) (by norm_num)
  | succ n ih =>
    have hcap' : height x < cap := by push_cast at hcap; linarith
    obtain ⟨j, hj⟩ := safe_column u openBond height hu B x hx
      (fun i => hdown x i hx) (hsearch x hx hcap')
    unfold Game.discountTrunc at *
    rw [Game.evaluation_succ, Game.bellman]
    apply le_trans (matrixValue_le_column rule _ j)
    apply finiteMax_le
    intro i
    obtain ⟨hnext, hheight, hpay⟩ := hj i
    let y := (game u openBond).next x i j
    have hncap : height y+n ≤ cap := by
      change height ((game u openBond).next x i j)+n ≤ cap
      push_cast at hcap ⊢
      linarith
    have htail := ih y hnext hncap
    have hid : (game u openBond).reward x i j = (1+height x-height y)/2 := by
      change _ = (1+height x-height ((game u openBond).next x i j))/2
      linarith
    rw [hid]
    calc
      _ ≤ rate*((1+height x-height y)/2) +
          (1-rate)*((1-(1-rate)^n)/2 + rate*(height y+A)/2) :=
        add_le_add_right (mul_le_mul_of_nonneg_left htail (sub_nonneg.mpr hr')) _
      _ = (1-(1-rate)^(n+1))/2 + rate*(height x+A)/2 -
          rate*rate*(height y+A)/2 := by rw [pow_succ]; ring
      _ ≤ _ := sub_le_self _ (div_nonneg (mul_nonneg (mul_nonneg hr hr)
        (by linarith [hbelow y hnext])) (by norm_num))

/-- Discounted counterpart of the confined prefix estimate with the
uncontrolled tail charged at most one per turn. -/
theorem confined_discount_upper (u : Bool → X) (openBond : X → Bool → Bool)
    (height : X →+ ℝ) (hu : ∀ i, height (u i) = 1) (B : X → Prop) (A cap : ℝ)
    (hbelow : ∀ x, B x → -A ≤ height x)
    (hdown : ∀ x i, B x → openBond x i = true → B (x-u i))
    (hsearch : ∀ x, B x → height x < cap → ∃ i, B (x+u i))
    (rule : Rule) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1)
    (n : ℕ) (x : X) (hx : B x) (hcap : height x+n ≤ cap) :
    (game u openBond).discountValue rule rate x ≤
      1/2 + rate*(height x+A)/2 + (1-rate)^n/2 := by
  have htail := (game u openBond).discountValue_tail rule hr hr' zero_le_one
    (reward_abs_le_one u openBond) n x
  have hprefix := confined_discountTrunc_upper u openBond height hu B A cap hbelow hdown
    hsearch rule hr.le hr' n x hx hcap
  linarith [(le_abs_self _).trans htail]

end Counterexample
end
end FiniteRange.Games
