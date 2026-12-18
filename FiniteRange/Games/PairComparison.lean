import FiniteRange.Games.Criteria
import FiniteRange.Games.Comparison

/-! S4: follow the active branches of the upper and lower one-turn bounds
from two ordered starts. Each inward step decreases their distance by one
unit; a common step contributes only the difference of the shared entries.
The resulting words may depend on the environment. -/

namespace FiniteRange.Games

noncomputable section

inductive PairStep
  | ordinary | leftInward | rightInward
  deriving DecidableEq

def exceptionCount : List PairStep → ℕ
  | [] => 0
  | .ordinary::s => exceptionCount s
  | .leftInward::s => exceptionCount s+1
  | .rightInward::s => exceptionCount s+1

def ordinaryCount : List PairStep → ℕ
  | [] => 0
  | .ordinary::s => ordinaryCount s+1
  | .leftInward::s => ordinaryCount s
  | .rightInward::s => ordinaryCount s

theorem pair_count_length (s : List PairStep) :
    ordinaryCount s+exceptionCount s = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => cases i <;> simp [ordinaryCount,exceptionCount] <;> omega

section Word

variable {X : Type*} [AddCommGroup X]

/-- Sum the centered common entry at each ordinary departure along a
comparison word. The exceptional displacements are e and zero on the left,
and -e and zero on the right. -/
def pairWordSum (A : X → ℝ) (e v : X) (left : Bool) : List PairStep → X → ℝ
  | [], _ => 0
  | .ordinary::s, x => A x+pairWordSum A e v left s (x+v)
  | .leftInward::s, x => pairWordSum A e v left s (if left then x+e else x)
  | .rightInward::s, x => pairWordSum A e v left s (if left then x else x-e)

namespace Game

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The two one-turn inequalities of S4 with a fixed shared entry. -/
def PairBounds (G : Game X I J) (rule : Rule) (e v : X) (A : X → ℝ) (M : ℝ) : Prop :=
  ∀ x f, min (-M+f (x-e)) (A x+f (x+v)) ≤ G.T rule f x ∧
    G.T rule f x ≤ max (M+f (x+e)) (A x+f (x+v))

/-- Deterministic word extraction from the two-start comparison. Ito or
independence assumptions do not enter this argument. -/
theorem pair_comparison_words (G : Game X I J) (rule : Rule) (e v : X)
    (A : X → ℝ) (μ M : ℝ) (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (hp : G.PairBounds rule e v A M) (n m : ℕ) (x : X) :
    ∃ word : List PairStep, word.length ≤ n ∧ exceptionCount word ≤ m ∧
      G.total rule n x-G.total rule n (x+m • e) ≤
        pairWordSum (fun x => A x-μ) e v true word x -
        pairWordSum (fun x => A x-μ) e v false word (x+m • e) +
        2*M*exceptionCount word := by
  induction n generalizing m x with
  | zero =>
    exact ⟨[],by simp,by simp [exceptionCount],
      by simp [Game.total,Game.evaluation,pairWordSum,exceptionCount]⟩
  | succ n ih =>
    cases m with
    | zero =>
      exact ⟨[],by simp,by simp [exceptionCount],by simp [pairWordSum,exceptionCount]⟩
    | succ m =>
      let y := x+(m+1) • e
      let f := G.total rule n
      have h₁ : G.total rule (n+1) x ≤ max (M+f (x+e)) (A x+f (x+v)) := (hp x f).2
      have h₂ : min (-M+f (y-e)) (A y+f (y+v)) ≤ G.total rule (n+1) y := (hp y f).1
      have hage (z : X) : |G.total rule (n+1) z-G.total rule n z| ≤ M := by
        simpa only [Nat.cast_one,mul_one] using G.total_age_bound rule hpay n 1 z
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
        change G.total rule (n+1) x-G.total rule (n+1) y ≤ _
        have hz := (abs_le.mp (hage y)).1
        dsimp [f] at h₁
        linarith
      · rw [max_eq_right (le_of_not_ge hleft)] at h₁
        by_cases hright : -M+f (y-e) ≤ A y+f (y+v)
        · rw [min_eq_left hright] at h₂
          obtain ⟨word,hlen,hcount,hword⟩ := ih m x
          rw [← hy] at hword
          refine ⟨.rightInward::word,by simp; omega,by simp [exceptionCount]; omega,?_⟩
          simp only [pairWordSum,if_true,Bool.false_eq_true,if_false,exceptionCount,Nat.cast_add,Nat.cast_one]
          change G.total rule (n+1) x-G.total rule (n+1) y ≤ _
          have hz := (abs_le.mp (hage x)).2
          dsimp [f] at h₂
          linarith
        · rw [min_eq_right (le_of_not_ge hright)] at h₂
          obtain ⟨word,hlen,hcount,hword⟩ := ih (m+1) (x+v)
          rw [hyv] at hword
          refine ⟨.ordinary::word,by simp; omega,by simpa [exceptionCount] using hcount,?_⟩
          simp only [pairWordSum,exceptionCount]
          change G.total rule (n+1) x-G.total rule (n+1) y ≤ _
          dsimp [f] at h₁ h₂
          linarith

/-- Apply the actual all-word deviation estimate at the two starting sites.
This is the deterministic S4 reduction from S3, with the stated constants
and no further assumption about how the comparison paths are selected. -/
theorem pair_comparison_of_word_bounds (G : Game X I J) (rule : Rule) (e v : X)
    (A : X → ℝ) (μ M : ℝ) (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M)
    (hp : G.PairBounds rule e v A M) (n m : ℕ) (x : X)
    {η K b : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K)
    (hl : ∀ word, |pairWordSum (fun x => A x-μ) e v true word x| ≤
      η*ordinaryCount word+K*exceptionCount word+b)
    (hr : ∀ word, |pairWordSum (fun x => A x-μ) e v false word (x+m • e)| ≤
      η*ordinaryCount word+K*exceptionCount word+b) :
    G.total rule n x-G.total rule n (x+m • e) ≤ 2*η*n+(2*K+2*M)*m+2*b := by
  obtain ⟨w,hlen,hcount,hw⟩ := G.pair_comparison_words rule e v A μ M hpay hp n m x
  have h₁ := (abs_le.mp (hl w)).2
  have h₂ := (abs_le.mp (hr w)).1
  have hk : ordinaryCount w ≤ n := by have h := pair_count_length w; omega
  have hk' : (ordinaryCount w:ℝ) ≤ n := by exact_mod_cast hk
  have hc' : (exceptionCount w:ℝ) ≤ m := by exact_mod_cast hcount
  have ho := mul_le_mul_of_nonneg_left hk' hη
  have hc := mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2*K+2*M)
  linarith

end Game
end Word
end
end FiniteRange.Games
