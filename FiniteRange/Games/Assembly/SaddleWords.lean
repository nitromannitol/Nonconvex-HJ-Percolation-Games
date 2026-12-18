import FiniteRange.Games.WordDeviation
import FiniteRange.Games.RandomField

/-! S5. Charge a loss on every deviation from one ordinary jump.
The word can depend on all the payments and the remaining horizon. -/
namespace FiniteRange.Games
noncomputable section
variable {X A : Type*} [AddCommGroup X]

theorem deviation_word (v : X) (ex : A → X) (height : X →+ ℤ)
    (F : ℕ → X → ℝ) (a : X → ℝ) (s P : ℝ) (hz : ∀ x, F 0 x=0)
    (step : ∀ n x, F (n+1) x ≤ s*a x + F n (x+v) ∨
      ∃ i, F (n+1) x ≤ F n (x+ex i)-P) (n : ℕ) (x : X) :
    ∃ w : List (Option A),
      (ordinarySites x (countedWord v ex w)).length ≤ n ∧
      F n x+P*wordExceptions (heightWord height (countedWord v ex w)) ≤
        s*((ordinarySites x (countedWord v ex w)).map a).sum := by
  induction n generalizing x with
  | zero =>
    exact ⟨[],by simp [countedWord,ordinarySites],by
      simp [countedWord,hz,heightWord,wordExceptions,ordinarySites]⟩
  | succ n ih =>
    rcases step n x with h|⟨i,h⟩
    · obtain ⟨w,hw,hw'⟩ := ih (x+v)
      refine ⟨none::w,?_,?_⟩
      · simpa [countedWord,ordinarySites] using hw
      · simp [countedWord,ordinarySites,heightWord,wordExceptions] at hw' ⊢
        linarith only [h,hw']
    · obtain ⟨w,hw,hw'⟩ := ih (x+ex i)
      refine ⟨some i::w,?_,?_⟩
      · simpa [countedWord,ordinarySites] using hw.trans (Nat.le_succ n)
      · simp [countedWord,ordinarySites,heightWord,wordExceptions] at hw' ⊢
        linarith only [h,hw']

end
end FiniteRange.Games
