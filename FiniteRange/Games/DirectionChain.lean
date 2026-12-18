import FiniteRange.Games.PairComparison
import Mathlib.Algebra.Module.BigOperators

/-! S4/H1: comparison along repeated directions is concatenated by
using each generator at most once with its full multiplicity. This
keeps the per-horizon errors independent of the number of steps. -/

namespace FiniteRange.Games

noncomputable section

variable {X K : Type*} [AddCommGroup X] [Fintype K]

def directionSum (e : K → X) (m : K → ℕ) : X := ∑ i, m i • e i

def directionPath (e : K → X) (m : K → ℕ) (x : X) (s : Finset K) : X :=
  x+∑ i ∈ s, m i • e i

/-- A comparison along each whole generator run yields the ordered
comparison along their combined displacement. Bounds are needed only
at the actual finite collection of intermediate partial sums. -/
theorem direction_chain (e : K → X) (m : K → ℕ) (F : X → ℝ) (x : X)
    (a : ℝ) (B : K → ℝ)
    (h : ∀ s : Finset K, ∀ i∉s,
      F (directionPath e m x s)-F (directionPath e m x s+m i • e i)≤a+B i*m i) :
    F x-F (x+directionSum e m)≤(Fintype.card K:ℝ)*a+∑ i : K, B i*m i := by
  classical
  have hh (s : Finset K) : F x-F (directionPath e m x s) ≤
      (s.card:ℝ)*a+∑ i∈s,B i*m i := by
    induction s using Finset.induction_on with
    | empty => simp [directionPath]
    | insert i s hi ih =>
      have hstep := h s i hi
      have he : directionPath e m x (insert i s)=directionPath e m x s+m i • e i := by
        simp [directionPath,Finset.sum_insert hi]
        abel
      rw [he,Finset.card_insert_of_notMem hi,Nat.cast_succ,Finset.sum_insert hi]
      linarith
  simpa [directionPath,directionSum] using hh Finset.univ

/-- Moving each generator the number of times dictated by the nonnegative
coordinates of a lattice basis gives a grouped representation. -/
theorem direction_sum_basis {L : Type*} [Fintype L]
    (e : K → X) (b : L → X) (w : L → K → ℕ)
    (hw : ∀ j, directionSum e (w j)=b j) (n : L → ℕ) :
    directionSum e (fun i => ∑ j : L, n j*w j i)=∑ j : L, n j • b j := by
  classical
  unfold directionSum at *
  simp_rw [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.smul_sum,hw]

end
end FiniteRange.Games
