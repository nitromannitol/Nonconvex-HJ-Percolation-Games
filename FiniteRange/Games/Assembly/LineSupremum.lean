import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The deterministic one-sided interval-sum recurrence of L9. Finiteness
of each supremum is supplied by the negative-mean concentration bound.
The empty sum occurs in both directions. -/
namespace FiniteRange.Games
noncomputable section

def rightIntervalSum (X : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0,_ => 0
  | n+1,z => X (z+1)+rightIntervalSum X n (z+1)

def leftIntervalSum (X : ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0,_ => 0
  | n+1,z => X z+leftIntervalSum X n (z-1)

def rightIntervalPeak (X : ℤ → ℝ) (z : ℤ) : ℝ := sSup (Set.range fun n => rightIntervalSum X n z)
def leftIntervalPeak (X : ℤ → ℝ) (z : ℤ) : ℝ := sSup (Set.range fun n => leftIntervalSum X n z)

theorem rightIntervalPeak_nonneg (X : ℤ → ℝ) (z : ℤ)
    (hb : BddAbove (Set.range fun n => rightIntervalSum X n z)) : 0 ≤ rightIntervalPeak X z :=
  le_csSup hb ⟨0,rfl⟩

theorem leftIntervalPeak_nonneg (X : ℤ → ℝ) (z : ℤ)
    (hb : BddAbove (Set.range fun n => leftIntervalSum X n z)) : 0 ≤ leftIntervalPeak X z :=
  le_csSup hb ⟨0,rfl⟩

theorem rightIntervalPeak_gain (X : ℤ → ℝ)
    (hb : ∀ z, BddAbove (Set.range fun n => rightIntervalSum X n z)) (z : ℤ) :
    X z ≤ rightIntervalPeak X (z-1)-rightIntervalPeak X z := by
  have h : rightIntervalPeak X z ≤ rightIntervalPeak X (z-1)-X z := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    have hh := le_csSup (hb (z-1)) (show rightIntervalSum X (n+1) (z-1) ∈ _ from ⟨n+1,rfl⟩)
    change rightIntervalSum X (n+1) (z-1) ≤ rightIntervalPeak X (z-1) at hh
    rw [rightIntervalSum,sub_add_cancel] at hh
    linarith
  linarith

theorem leftIntervalPeak_gain (X : ℤ → ℝ)
    (hb : ∀ z, BddAbove (Set.range fun n => leftIntervalSum X n z)) (z : ℤ) :
    X z ≤ leftIntervalPeak X z-leftIntervalPeak X (z-1) := by
  have h : leftIntervalPeak X (z-1) ≤ leftIntervalPeak X z-X z := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    have hh := le_csSup (hb z) (show leftIntervalSum X (n+1) z ∈ _ from ⟨n+1,rfl⟩)
    change leftIntervalSum X (n+1) z ≤ leftIntervalPeak X z at hh
    rw [leftIntervalSum] at hh
    linarith
  linarith

end
end FiniteRange.Games
