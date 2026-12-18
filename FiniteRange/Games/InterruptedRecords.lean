import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! O4: interrupted or slow blocks can spoil only a controlled number
of otherwise fast record-height increases. This is deterministic and
holds for every realized path of the public chance tree. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

def endpointRecord (h : ℕ→ℝ) : ℕ→ℝ
  | 0 => h 0
  | n+1 => max (endpointRecord h n) (h (n+1))

def recordDrawdown (h : ℕ→ℝ) (n : ℕ) : ℝ := endpointRecord h n-h n

theorem endpointRecord_ge (h : ℕ→ℝ) (n : ℕ) : h n≤endpointRecord h n := by
  cases n with
  | zero => rfl
  | succ n => exact le_max_right _ _

theorem recordDrawdown_nonneg (h : ℕ→ℝ) (n : ℕ) : 0≤recordDrawdown h n :=
  sub_nonneg.mpr (endpointRecord_ge h n)

theorem recordDrawdown_step (h : ℕ→ℝ) (n : ℕ) :
    recordDrawdown h (n+1)=max 0 (recordDrawdown h n-(h (n+1)-h n)) := by
  change max (endpointRecord h n) (h (n+1))-h (n+1)=max 0 ((endpointRecord h n-h n)-(h (n+1)-h n))
  rw [← max_sub_sub_right,sub_self,max_comm 0]
  congr 1
  ring

def missedFast (h : ℕ→ℝ) (bad : ℕ→Prop) (a : ℝ) (n : ℕ) : ℝ :=
  if ¬bad n ∧ endpointRecord h (n+1)-endpointRecord h n<a/2 then 1 else 0

def slowCount (bad : ℕ→Prop) (n : ℕ) : ℝ := if bad n then 1 else 0

theorem record_missed_step (h : ℕ→ℝ) (bad : ℕ→Prop) {a B : ℝ} (ha : 0<a) (hB : 0≤B)
    (hstep : ∀ k, -B≤h (k+1)-h k) (hgood : ∀ k, ¬bad k → a≤h (k+1)-h k) (k : ℕ) :
    recordDrawdown h (k+1)+a/2*missedFast h bad a k≤recordDrawdown h k+B*slowCount bad k := by
  classical
  have hd := recordDrawdown_nonneg h k
  by_cases hb : bad k
  · simp only [missedFast,slowCount,hb,not_true_eq_false,false_and,if_false,if_true,mul_zero,mul_one,add_zero]
    rw [recordDrawdown_step]
    exact max_le (by linarith) (by linarith [hstep k])
  · have ha' := hgood k hb
    simp only [slowCount,hb,if_false,mul_zero,add_zero,missedFast,not_false_eq_true,true_and]
    split
    · rename_i hmiss
      unfold recordDrawdown at *
      linarith only [hmiss,ha']
    · rw [mul_zero,add_zero,recordDrawdown_step]
      exact max_le hd (by linarith)

theorem record_misses_le_bad (h : ℕ→ℝ) (bad : ℕ→Prop) {a B : ℝ} (ha : 0<a) (hB : 0≤B)
    (hstep : ∀ k, -B≤h (k+1)-h k) (hgood : ∀ k, ¬bad k → a≤h (k+1)-h k) (n : ℕ) :
    (∑ k∈Finset.range n, missedFast h bad a k)≤(2*B/a)*∑ k∈Finset.range n, slowCount bad k := by
  have ht : recordDrawdown h n+a/2*(∑ k∈Finset.range n,missedFast h bad a k)≤
      B*∑ k∈Finset.range n,slowCount bad k := by
    induction n with
    | zero => simp [recordDrawdown,endpointRecord]
    | succ n ih =>
      simp only [Finset.sum_range_succ,mul_add]
      linarith only [ih,record_missed_step h bad ha hB hstep hgood n]
  have hnon := recordDrawdown_nonneg h n
  have hh : a*(∑ k∈Finset.range n,missedFast h bad a k)≤
      2*B*∑ k∈Finset.range n,slowCount bad k := by linarith only [ht,hnon]
  have hh' := (le_div_iff₀ ha).mpr (by nlinarith only [hh] :
      (∑ k∈Finset.range n,missedFast h bad a k)*a≤2*B*∑ k∈Finset.range n,slowCount bad k)
  exact hh'.trans_eq (by ring)

end
end FiniteRange.Games
