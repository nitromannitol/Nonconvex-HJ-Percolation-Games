import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! L7: shorter increasing blocks, with length the integer fourth root
of elapsed time plus one. This leaves enough independent public-coin
increments for summable concentration of the accumulated error. -/

namespace FiniteRange.Games

def shortBlockLength (t : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (t+1))

def shortRemaining : ℕ → ℕ
  | 0 => 1
  | t+1 => if shortRemaining t=1 then shortBlockLength (t+1) else shortRemaining t-1

theorem shortBlockLength_pos (t : ℕ) : 0<shortBlockLength t := by
  unfold shortBlockLength
  exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))

theorem shortBlockLength_mono : Monotone shortBlockLength :=
  fun _ _ h => Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.add_le_add_right h 1))

theorem shortBlockLength_bounds (t : ℕ) : shortBlockLength t^4≤t+1 ∧ t+1<(shortBlockLength t+1)^4 := by
  let b := shortBlockLength t
  have h₁ : b^2≤Nat.sqrt (t+1) := Nat.sqrt_le' _
  have h₂ := Nat.sqrt_le' (t+1)
  have h₃ : Nat.sqrt (t+1)<(b+1)^2 := Nat.lt_succ_sqrt' _
  have h₄ := Nat.lt_succ_sqrt' (t+1)
  constructor
  · exact (show b^4≤(Nat.sqrt (t+1))^2 by rw [show b^4=(b^2)^2 by ring]; gcongr).trans h₂
  · have h : Nat.sqrt (t+1)+1≤(b+1)^2 := by omega
    exact h₄.trans_le (by rw [show (b+1)^4=((b+1)^2)^2 by ring]; gcongr)

theorem shortRemaining_bounds (t : ℕ) : 0<shortRemaining t ∧ shortRemaining t≤shortBlockLength t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [shortRemaining]
    by_cases ht : shortRemaining t=1
    · simp [ht,shortBlockLength_pos]
    · rw [if_neg ht]
      exact ⟨by omega,(Nat.sub_le _ _).trans (ih.2.trans (shortBlockLength_mono (Nat.le_succ _)))⟩

theorem shortRemaining_step (t : ℕ) : shortRemaining (t+1)+1=shortRemaining t+
    (if shortRemaining t=1 then shortBlockLength (t+1) else 0) := by
  rw [shortRemaining]
  by_cases ht : shortRemaining t=1
  · simp [ht,add_comm]
  · simp only [ht,if_false,add_zero]
    have h := (shortRemaining_bounds t).1
    omega

theorem shortBoundary_sum (n : ℕ) :
    ∑ k∈Finset.range n,(if shortRemaining k=1 then shortBlockLength (k+1) else 0)=n+shortRemaining n-1 := by
  have h : (∑ k∈Finset.range n,(if shortRemaining k=1 then shortBlockLength (k+1) else 0))+1=n+shortRemaining n := by
    induction n with
    | zero => simp [shortRemaining]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h := shortRemaining_step n
      omega
  omega

theorem shortBoundary_sum_le (n : ℕ) :
    ∑ k∈Finset.range n,(if shortRemaining k=1 then (shortBlockLength (k+1):ℝ) else 0)≤2*(n+1:ℕ) := by
  have hb := shortBoundary_sum n
  have hr := (shortRemaining_bounds n).2
  have hl : shortBlockLength n≤n+1 := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
  have h : ∑ k∈Finset.range n,(if shortRemaining k=1 then shortBlockLength (k+1) else 0)≤2*(n+1) := by omega
  exact_mod_cast h

end FiniteRange.Games
