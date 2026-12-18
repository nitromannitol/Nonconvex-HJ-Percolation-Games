import FiniteRange.Games.PairComparison

/-! S4: the word extraction needs only adjacent-age control and the two
one-turn envelopes. This formulation also applies to site-dependent
order probabilities. -/
namespace FiniteRange.Games
noncomputable section
variable {X : Type*} [AddCommGroup X]

theorem sequence_pair_comparison_words (W : ℕ→X→ℝ) (e v : X)
    (A : X→ℝ) (mean M : ℝ) (hzero : ∀ x, W 0 x=0)
    (hage : ∀ n x, |W (n+1) x-W n x|≤M)
    (hp : ∀ n x, min (-M+W n (x-e)) (A x+W n (x+v))≤W (n+1) x ∧
      W (n+1) x≤max (M+W n (x+e)) (A x+W n (x+v))) (n m : ℕ) (x : X) :
    ∃ word : List PairStep, word.length ≤ n ∧ exceptionCount word ≤ m ∧
      W n x-W n (x+m • e) ≤
        pairWordSum (fun x => A x-mean) e v true word x -
        pairWordSum (fun x => A x-mean) e v false word (x+m • e) +
        2*M*exceptionCount word := by
  induction n generalizing m x with
  | zero =>
    exact ⟨[],by simp,by simp [exceptionCount],
      by simp [hzero,pairWordSum,exceptionCount]⟩
  | succ n ih =>
    cases m with
    | zero =>
      exact ⟨[],by simp,by simp [exceptionCount],by simp [pairWordSum,exceptionCount]⟩
    | succ m =>
      let y := x+(m+1) • e
      let f := W n
      have h₁ : W (n+1) x ≤ max (M+f (x+e)) (A x+f (x+v)) := (hp n x).2
      have h₂ : min (-M+f (y-e)) (A y+f (y+v)) ≤ W (n+1) y := (hp n y).1
      have hy : y-e = x+m • e := by
        dsimp [y]
        rw [succ_nsmul]
        abel
      have hy' : x+e + m • e = y := by
        dsimp [y]
        rw [succ_nsmul]
        abel
      have hyv : x+v+(m+1) • e = y+v := by dsimp [y]; abel
      by_cases hleft : A x+f (x+v) ≤ M+f (x+e)
      · rw [max_eq_left hleft] at h₁
        obtain ⟨word,hlen,hcount,hword⟩ := ih m (x+e)
        rw [hy'] at hword
        refine ⟨.leftInward::word,by simp; omega,by simp [exceptionCount]; omega,?_⟩
        simp only [pairWordSum,if_true,Bool.false_eq_true,if_false,exceptionCount,Nat.cast_add,Nat.cast_one]
        change W (n+1) x-W (n+1) y ≤ _
        have hz := (abs_le.mp (hage n y)).1
        dsimp [f] at h₁
        linarith
      · rw [max_eq_right (le_of_not_ge hleft)] at h₁
        by_cases hright : -M+f (y-e) ≤ A y+f (y+v)
        · rw [min_eq_left hright] at h₂
          obtain ⟨word,hlen,hcount,hword⟩ := ih m x
          rw [← hy] at hword
          refine ⟨.rightInward::word,by simp; omega,by simp [exceptionCount]; omega,?_⟩
          simp only [pairWordSum,if_true,Bool.false_eq_true,if_false,exceptionCount,Nat.cast_add,Nat.cast_one]
          change W (n+1) x-W (n+1) y ≤ _
          have hz := (abs_le.mp (hage n x)).2
          dsimp [f] at h₂
          linarith
        · rw [min_eq_right (le_of_not_ge hright)] at h₂
          obtain ⟨word,hlen,hcount,hword⟩ := ih (m+1) (x+v)
          rw [hyv] at hword
          refine ⟨.ordinary::word,by simp; omega,by simpa [exceptionCount] using hcount,?_⟩
          simp only [pairWordSum,exceptionCount]
          change W (n+1) x-W (n+1) y ≤ _
          dsimp [f] at h₁ h₂
          linarith

/-- Apply the actual all-word deviation estimate at the two starting sites.
This is the deterministic S4 reduction from S3, with the stated constants
and no further assumption about how the comparison paths are selected. -/
theorem sequence_pair_comparison_of_word_bounds (W : ℕ→X→ℝ) (e v : X)
    (A : X→ℝ) (mean M : ℝ) (hM : 0≤M) (hzero : ∀ x, W 0 x=0)
    (hage : ∀ n x, |W (n+1) x-W n x|≤M)
    (hp : ∀ n x, min (-M+W n (x-e)) (A x+W n (x+v))≤W (n+1) x ∧
      W (n+1) x≤max (M+W n (x+e)) (A x+W n (x+v))) (n m : ℕ) (x : X)
    {η K b : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hl : ∀ word, |pairWordSum (fun x => A x-mean) e v true word x| ≤
      η*ordinaryCount word+K*exceptionCount word+b)
    (hr : ∀ word, |pairWordSum (fun x => A x-mean) e v false word (x+m • e)| ≤
      η*ordinaryCount word+K*exceptionCount word+b) :
    W n x-W n (x+m • e) ≤ 2*η*n+(2*K+2*M)*m+2*b := by
  obtain ⟨w,hlen,hcount,hw⟩ := sequence_pair_comparison_words W e v A mean M hzero hage hp n m x
  have h₁ := (abs_le.mp (hl w)).2
  have h₂ := (abs_le.mp (hr w)).1
  have hk : ordinaryCount w ≤ n := by have h := pair_count_length w; omega
  have hk' : (ordinaryCount w:ℝ) ≤ n := by exact_mod_cast hk
  have hc' : (exceptionCount w:ℝ) ≤ m := by exact_mod_cast hcount
  have ho := mul_le_mul_of_nonneg_left hk' hη
  have hc := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*K+2*M)
  linarith

end
end FiniteRange.Games
