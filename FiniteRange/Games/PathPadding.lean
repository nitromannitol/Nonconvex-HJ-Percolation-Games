import FiniteRange.Games.OnePlayer
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! O2: rational padding in integer action counts. The template need only
come from a finite set depending on tolerance, and may be chosen separately
for each maximizing path. -/

namespace FiniteRange.Games

noncomputable section

variable {X A : Type*} [AddCommGroup X] [Fintype A] [Nonempty A] [DecidableEq A]

def actionTemplate (counts : A → ℕ) : Multiset A :=
  ∑ i, Multiset.replicate (counts i) i

omit [Nonempty A] in
theorem actionTemplate_count (counts : A → ℕ) (i : A) :
    (actionTemplate counts).count i = counts i := by
  classical
  rw [actionTemplate,Multiset.count_sum']
  simp [Multiset.count_replicate]

omit [Nonempty A] in
theorem actionTemplate_card (counts : A → ℕ) :
    (actionTemplate counts).card = ∑ i, counts i := by
  classical
  unfold actionTemplate
  induction (Finset.univ : Finset A) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi,Multiset.card_add,ih]

def templateDisplacement (q : A → X) (s : Multiset A) : X := (s.map q).sum

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem templateDisplacement_nsmul (q : A → X) (s : Multiset A) (j : ℕ) :
    templateDisplacement q (j • s) = j • templateDisplacement q s := by
  induction j with
  | zero => simp [templateDisplacement]
  | succ j ih => simp [succ_nsmul,templateDisplacement,Multiset.map_add,Multiset.sum_add,
      show ((j • s).map q).sum = j • (s.map q).sum from ih]

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem templateDisplacement_add (q : A → X) (s t : Multiset A) :
    templateDisplacement q (s+t) = templateDisplacement q s+templateDisplacement q t := by
  simp [templateDisplacement,Multiset.map_add,Multiset.sum_add]

omit [Fintype A] [Nonempty A] [DecidableEq A] in
theorem template_card_nsmul (s : Multiset A) (j : ℕ) : (j • s).card = j*s.card := by
  induction j with
  | zero => simp
  | succ j ih => simp [succ_nsmul,Multiset.card_add,ih,Nat.succ_mul]

omit [Nonempty A] in
/-- Appending actions up to the specified multiset of counts preserves the
prefix reward when all payments are nonnegative. -/
theorem pad_path_endpoint [DecidableEq X] (q : A → X) (g : X → A → ℝ)
    (hg : ∀ x i, 0 ≤ g x i) (x : X) (w : List A) (s : Multiset A) (j : ℕ)
    (hcounts : (w : Multiset A) ≤ j • s) :
    pathReward q g x w ≤ endpointTotal q g (j*s.card) x (x+j • templateDisplacement q s) := by
  let pad := (j • s-(w:Multiset A)).toList
  have he : ((w++pad:List A):Multiset A) = j • s := by
    rw [← Multiset.coe_add,show (pad:Multiset A) = j • s-(w:Multiset A) from Multiset.coe_toList _,
      add_tsub_cancel_of_le hcounts]
  have hlen : (w++pad).length = j*s.card := by
    rw [← Multiset.coe_card,he,template_card_nsmul]
  have hdisp : pathDisplacement q (w++pad) = j • templateDisplacement q s := by
    change templateDisplacement q ((w++pad:List A):Multiset A) = _
    rw [he,templateDisplacement_nsmul]
  have h := pathReward_le_endpointTotal q g (j*s.card) x
    (x+j • templateDisplacement q s) (w++pad) hlen (by rw [hdisp])
  rw [pathReward_append] at h
  linarith [pathReward_nonneg q g hg (x+pathDisplacement q w) pad]

omit [Nonempty A] in
/-- Given a fixed positive denominator h, the rounded count template has
at most h+|A| actions and dominates the original word after repeating it
floor(n/h)+1 times. -/
theorem rounded_template (w : List A) (h : ℕ) (hh : 0 < h) (hn : 0 < w.length) :
    ∃ s : Multiset A, s.card ≤ h+Fintype.card A ∧
      (w : Multiset A) ≤ (w.length/h+1) • s := by
  classical
  let n := w.length
  let t := (w:Multiset A)
  let count : A → ℕ := fun i => h*t.count i/n+1
  let s := actionTemplate count
  have hn' : 0 < n := hn
  have hdiv (i : A) : n*(h*t.count i/n) ≤ h*t.count i := Nat.mul_div_le _ _
  have hsum : ∑ i : A, t.count i = n := by
    simpa [t,n] using (Multiset.sum_count_eq_card (s := Finset.univ) (m := t) (fun _ _ => Finset.mem_univ _))
  have hsum' : n*(∑ i : A, h*t.count i/n) ≤ h*n := by
    calc
      _ = ∑ i, n*(h*t.count i/n) := Finset.mul_sum _ _ _
      _ ≤ ∑ i, h*t.count i := Finset.sum_le_sum (fun i _ => hdiv i)
      _ = h*n := by rw [← Finset.mul_sum,hsum]
  have hsum'' : (∑ i : A, h*t.count i/n) ≤ h := by
    apply Nat.le_of_mul_le_mul_left _ hn'
    simpa only [mul_comm h n] using hsum'
  refine ⟨s,?_,?_⟩
  · rw [actionTemplate_card]
    simp only [count,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact Nat.add_le_add_right hsum'' _
  · apply Multiset.le_iff_count.mpr
    intro i
    rw [Multiset.count_nsmul,actionTemplate_count]
    change t.count i ≤ (n/h+1)*count i
    have h₁ : h*t.count i < n*count i := by
      have hm := Nat.mod_lt (h*t.count i) hn'
      have hd := Nat.mod_add_div (h*t.count i) n
      dsimp [count]
      nlinarith
    have h₂ : n < (n/h+1)*h := by
      have hm := Nat.mod_lt n hh
      have hd := Nat.mod_add_div n h
      nlinarith
    by_contra! hc
    have h₃ := Nat.mul_lt_mul_of_pos_left hc hn'
    have h₄ := Nat.mul_lt_mul_of_pos_left h₁ (Nat.succ_pos (n/h))
    have h₅ := Nat.mul_le_mul_right (t.count i) h₂.le
    have hcontr : n*t.count i < n*((n/h+1)*count i) := calc
      _ ≤ ((n/h+1)*h)*t.count i := h₅
      _ = (n/h+1)*(h*t.count i) := by ring
      _ < (n/h+1)*(n*count i) := h₄
      _ = _ := by ring
    exact (not_lt_of_ge h₃.le) hcontr

omit [Nonempty A] in
/-- If there is any nonzero move, one can insist on a nonzero displacement
of the template at the expense of at most one extra action. -/
theorem rounded_nonzero_template (q : A → X) (hmove : ∃ i, q i ≠ 0)
    (w : List A) (h : ℕ) (hh : 0 < h) (hn : 0 < w.length) :
    ∃ s : Multiset A, 0 < s.card ∧ s.card ≤ h+Fintype.card A+1 ∧
      templateDisplacement q s ≠ 0 ∧ (w : Multiset A) ≤ (w.length/h+1) • s := by
  obtain ⟨s,hs,hcount⟩ := rounded_template w h hh hn
  by_cases hz : templateDisplacement q s = 0
  · obtain ⟨i,hi⟩ := hmove
    refine ⟨s+{i},by simp,by simp [Multiset.card_add]; omega,?_,?_⟩
    · rw [templateDisplacement_add,hz]
      simpa [templateDisplacement] using hi
    · exact hcount.trans (nsmul_le_nsmul_right (le_add_of_nonneg_right (show 0 ≤ ({i}:Multiset A) from zero_le)) _)
  · refine ⟨s,?_,by omega,hz,hcount⟩
    by_contra! hzero
    have hcard : s.card = 0 := by omega
    have hnil := Multiset.card_eq_zero.mp hcard
    exact hz (by simp [hnil,templateDisplacement])

end
end FiniteRange.Games
