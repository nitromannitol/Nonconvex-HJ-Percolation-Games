import FiniteRange.Games.Comparison

/-! O1: deleting a finite band of levels under strict integer progress.
The comparison uses a decreasing bound on the number of departures still
possible in that band, so it also applies to history-dependent play. -/

namespace FiniteRange.Games

noncomputable section

def remainingBand (lo hi h : ℤ) : ℤ := max 0 (hi+1-max lo h)

theorem remainingBand_nonneg (lo hi h : ℤ) : 0 ≤ remainingBand lo hi h :=
  le_max_left _ _

theorem remainingBand_le (lo hi h : ℤ) (hle : lo ≤ hi) :
    remainingBand lo hi h ≤ hi+1-lo := by
  unfold remainingBand
  have h := le_max_left lo h
  omega

theorem remainingBand_antitone (lo hi : ℤ) : Antitone (remainingBand lo hi) := by
  intro a b hab
  unfold remainingBand
  have h : max lo a ≤ max lo b := max_le_max le_rfl hab
  omega

theorem remainingBand_decreases {lo hi h h' : ℤ} (hl : lo ≤ h) (hh : h ≤ hi)
    (hstep : h < h') : remainingBand lo hi h' +1 ≤ remainingBand lo hi h := by
  unfold remainingBand
  rw [max_eq_right hl, max_eq_right (by omega : 0 ≤ hi+1-h)]
  have h : h' ≤ max lo h' := le_max_right _ _
  omega

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- If all moves strictly increase an integer height and a perturbation of
the payments is supported on one band, its total-value effect is bounded
by the band width times the uniform payment error, independently of age. -/
theorem oriented_band_comparison (G H : Game X I J) (rule : Rule)
    (height : X → ℤ) (lo hi : ℤ) (hle : lo ≤ hi)
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (hprogress : ∀ x i j, height x < height (G.next x i j)) {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j-H.reward x i j| ≤ M)
    (hout : ∀ x, ¬(lo ≤ height x ∧ height x ≤ hi) → ∀ i j, G.reward x i j = H.reward x i j)
    (n : ℕ) (x : X) :
    |G.total rule n x-H.total rule n x| ≤ M*(hi+1-lo : ℤ) := by
  have hlocal : ∀ n x, |G.total rule n x-H.total rule n x| ≤
      M*(remainingBand lo hi (height x) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro x
      simp only [total,evaluation,sub_self,abs_zero]
      exact mul_nonneg hM (by exact_mod_cast remainingBand_nonneg lo hi (height x))
    | succ n ih =>
      intro x
      simp only [total,evaluation_succ,bellman,one_mul]
      change |matrixValue rule (fun i j => G.reward x i j+G.total rule n (G.next x i j)) -
        matrixValue rule (fun i j => H.reward x i j+H.total rule n (H.next x i j))| ≤ _
      apply matrixValue_abs_sub_le
      intro i j
      rw [← hnext]
      have hp := ih (G.next x i j)
      rw [show G.reward x i j + G.total rule n (G.next x i j) -
          (H.reward x i j + H.total rule n (G.next x i j)) =
        (G.reward x i j-H.reward x i j)+(G.total rule n (G.next x i j)-H.total rule n (G.next x i j)) by ring]
      apply (abs_add_le _ _).trans
      by_cases hin : lo ≤ height x ∧ height x ≤ hi
      · have hs := remainingBand_decreases hin.1 hin.2 (hprogress x i j)
        have hs' : (remainingBand lo hi (height (G.next x i j)) : ℝ)+1 ≤
            (remainingBand lo hi (height x):ℝ) := by exact_mod_cast hs
        have hb := mul_le_mul_of_nonneg_left hs' hM
        linarith [hpay x i j]
      · rw [hout x hin i j,sub_self,abs_zero,zero_add]
        exact hp.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast remainingBand_antitone lo hi (hprogress x i j).le) hM)
  exact (hlocal n x).trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast remainingBand_le lo hi (height x) hle) hM)

end Game
end
end FiniteRange.Games
