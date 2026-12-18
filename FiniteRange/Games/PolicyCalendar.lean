import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! L7: successive blocks of lengths 1,2,4,... . The remaining horizon
never exceeds elapsed time plus one, and the sum of the new block
lengths through any prefix is at most twice its length plus two. -/

namespace FiniteRange.Games

def policyCalendar : ℕ → ℕ×ℕ
  | 0 => (1,1)
  | t+1 => let (b,r) := policyCalendar t
    if r=1 then (2*b,2*b) else (b,r-1)

def policyBlock (t : ℕ) : ℕ := (policyCalendar t).1
def policyRemaining (t : ℕ) : ℕ := (policyCalendar t).2

theorem policyCalendar_succ (t : ℕ) :
    policyCalendar (t+1)=if policyRemaining t=1 then
      (2*policyBlock t,2*policyBlock t) else (policyBlock t,policyRemaining t-1) := by
  unfold policyCalendar
  rfl

theorem policyCalendar_invariant (t : ℕ) :
    0<policyRemaining t ∧ policyRemaining t≤policyBlock t ∧
      t+policyRemaining t+1=2*policyBlock t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases ih with ⟨hr,hrb,h⟩
    have he₁ : policyBlock (t+1)=(policyCalendar (t+1)).1 := rfl
    have he₂ : policyRemaining (t+1)=(policyCalendar (t+1)).2 := rfl
    rw [he₁,he₂,policyCalendar_succ]
    by_cases hr₁ : policyRemaining t=1
    · simp [hr₁]
      omega
    · simp [hr₁]
      omega

theorem policyRemaining_pos (t : ℕ) : 0<policyRemaining t := (policyCalendar_invariant t).1

theorem policyRemaining_le (t : ℕ) : policyRemaining t≤t+1 := by
  obtain ⟨hr,hrb,h⟩ := policyCalendar_invariant t
  omega

theorem policyRemaining_succ_of_ne (t : ℕ) (h : policyRemaining t≠1) :
    policyRemaining (t+1)=policyRemaining t-1 := by
  change (policyCalendar (t+1)).2=_
  rw [policyCalendar_succ,if_neg h]

theorem policyBoundary_sum (n : ℕ) :
    (∑ t∈Finset.range n, if policyRemaining t=1 then t+2 else 0)+2=2*policyBlock n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have he₁ : policyBlock (n+1)=(policyCalendar (n+1)).1 := rfl
    rw [he₁,policyCalendar_succ]
    obtain ⟨hr,hrb,h⟩ := policyCalendar_invariant n
    by_cases he : policyRemaining n=1
    · simp [he]
      omega
    · simp [he]
      omega

theorem policyBoundary_sum_le (n : ℕ) :
    (∑ t∈Finset.range n, if policyRemaining t=1 then (t:ℝ)+2 else 0)≤2*(n+1:ℕ) := by
  have h := policyBoundary_sum n
  have hr := policyCalendar_invariant n
  have hb : policyBlock n≤n+1 := by omega
  have hh : (∑ t∈Finset.range n, if policyRemaining t=1 then t+2 else 0)≤2*(n+1) := by omega
  exact_mod_cast hh

end FiniteRange.Games
