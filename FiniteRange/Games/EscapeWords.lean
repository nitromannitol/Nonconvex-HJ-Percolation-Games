import FiniteRange.Games.PairComparison
import FiniteRange.Games.WordDeviation

/-! S5: large tilts in a cone about a pure-symbol zero charge every
exception in the upper and lower one-turn bounds. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [AddCommGroup X] [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def simpleWordTotal (A : X → ℝ) (e v : X) (B : ℝ) : List Bool → X → ℝ
  | [],_ => 0
  | true::w,x => A x+simpleWordTotal A e v B w (x+v)
  | false::w,x => B+simpleWordTotal A e v B w (x+e)

def simpleWord (v e : X) (w : List Bool) : MoveWord X :=
  w.map (fun r => (r,if r then v else e))

theorem simpleWord_total (A : X → ℝ) (e v : X) (B μ : ℝ) (height : X →+ ℤ)
    (w : List Bool) (x : X) :
    simpleWordTotal A e v B w x =
      ((ordinarySites x (simpleWord v e w)).map (fun x => A x-μ)).sum+
      μ*(ordinarySites x (simpleWord v e w)).length+
      B*wordExceptions (heightWord height (simpleWord v e w)) := by
  induction w generalizing x with
  | nil => simp [simpleWord,simpleWordTotal,ordinarySites,heightWord,wordExceptions]
  | cons a w ih =>
    simp only [simpleWord,heightWord] at ih
    cases a <;> simp [simpleWord,simpleWordTotal,ordinarySites,heightWord,wordExceptions,
      simpleWord,heightWord,ih] <;> ring

theorem simpleWord_counts (v e : X) (height : X →+ ℤ) (w : List Bool) (x : X) :
    (ordinarySites x (simpleWord v e w)).length+
      wordExceptions (heightWord height (simpleWord v e w))=w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    cases a
    · have h := ih (x+e)
      simp [simpleWord,ordinarySites,heightWord,wordExceptions,simpleWord,heightWord] at *
      omega
    · have h := ih (x+v)
      simp [simpleWord,ordinarySites,heightWord,wordExceptions,simpleWord,heightWord] at *
      omega

theorem simpleWord_as_counted (v e : X) (w : List Bool) :
    simpleWord v e w = countedWord v (fun _ : Unit => e)
      (w.map (fun r => if r then none else some ())) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [simpleWord,countedWord] at ih
    cases a <;> simp [simpleWord,countedWord,ih]

namespace Game

/-- Every value between one-turn min/max envelopes admits two deterministic
word witnesses, even though the witnesses need not be known beforehand. -/
theorem total_simple_envelopes (G : Game X I J) (rule : Rule) (e v : X) (A : X → ℝ)
    (lo hi : ℝ)
    (h : ∀ x f, min (lo+f (x-e)) (A x+f (x+v)) ≤ G.T rule f x ∧
      G.T rule f x ≤ max (hi+f (x+e)) (A x+f (x+v)))
    (n : ℕ) (x : X) :
    ∃ w₁ w₂ : List Bool, w₁.length=n ∧ w₂.length=n ∧
      simpleWordTotal A (-e) v lo w₁ x ≤ G.total rule n x ∧
      G.total rule n x ≤ simpleWordTotal A e v hi w₂ x := by
  induction n generalizing x with
  | zero => exact ⟨[],[],rfl,rfl,le_rfl,le_rfl⟩
  | succ n ih =>
    let f := G.total rule n
    have hp := h x f
    change min (lo+f (x-e)) (A x+f (x+v)) ≤ G.total rule (n+1) x ∧
      G.total rule (n+1) x ≤ max (hi+f (x+e)) (A x+f (x+v)) at hp
    obtain ⟨w₁,_,hlen₁,_,hl,_⟩ := ih (x-e)
    obtain ⟨_,w₂,_,hlen₂,_,hu⟩ := ih (x+e)
    obtain ⟨w₃,w₄,hlen₃,hlen₄,hl',hu'⟩ := ih (x+v)
    have hlow : ∃ w : List Bool, w.length=n+1 ∧
        simpleWordTotal A (-e) v lo w x ≤ G.total rule (n+1) x := by
      by_cases ht : lo+f (x-e)≤A x+f (x+v)
      · refine ⟨false::w₁,by simp [hlen₁],?_⟩
        exact (by simpa [simpleWordTotal,sub_eq_add_neg] using add_le_add_right hl lo :
          simpleWordTotal A (-e) v lo (false::w₁) x ≤ lo+f (x-e)).trans
          (by simpa [min_eq_left ht] using hp.1)
      · refine ⟨true::w₃,by simp [hlen₃],?_⟩
        exact (add_le_add_right hl' (A x)).trans (by simpa [min_eq_right (le_of_not_ge ht)] using hp.1)
    have hhigh : ∃ w : List Bool, w.length=n+1 ∧
        G.total rule (n+1) x ≤ simpleWordTotal A e v hi w x := by
      by_cases ht : A x+f (x+v)≤hi+f (x+e)
      · refine ⟨false::w₂,by simp [hlen₂],?_⟩
        exact (by simpa [max_eq_left ht] using hp.2 : G.total rule (n+1) x≤hi+f (x+e)).trans
          (add_le_add_right hu hi)
      · refine ⟨true::w₄,by simp [hlen₄],?_⟩
        exact (by simpa [max_eq_right (le_of_not_ge ht)] using hp.2 :
          G.total rule (n+1) x≤A x+f (x+v)).trans (add_le_add_right hu' (A x))
    obtain ⟨l,hln,hlow⟩ := hlow
    obtain ⟨r,hrn,hhigh⟩ := hhigh
    exact ⟨l,r,hln,hrn,hlow,hhigh⟩

/-- The cone losses dominate the exception charge, so S3 bounds the actual
finite horizon value by the ordinary payment mean to within η per turn
and a common additive error b. -/
theorem escape_from_word_estimates (G : Game X I J) (rule : Rule) (e v : X) (A : X → ℝ)
    (lo hi μ η P b : ℝ) (hη : 0≤η)
    (hlo : μ+P≤lo) (hhi : hi≤μ-P)
    (h : ∀ x f, min (lo+f (x-e)) (A x+f (x+v)) ≤ G.T rule f x ∧
      G.T rule f x ≤ max (hi+f (x+e)) (A x+f (x+v)))
    (height : X →+ ℤ) (n : ℕ) (x : X)
    (hwords : ∀ e'∈({e,-e}:Set X), ∀ w : List Bool,
      |((ordinarySites x (simpleWord v e' w)).map (fun x => A x-μ)).sum| ≤
      η*(ordinarySites x (simpleWord v e' w)).length+
        P*wordExceptions (heightWord height (simpleWord v e' w))+b) :
    |G.total rule n x-μ*n| ≤ η*n+b := by
  obtain ⟨l,r,hl,hr,h₁,h₂⟩ := G.total_simple_envelopes rule e v A lo hi h n x
  have h₃ := (abs_le.mp (hwords (-e) (by simp) l)).1
  have h₄ := (abs_le.mp (hwords e (by simp) r)).2
  rw [simpleWord_total A (-e) v lo μ height] at h₁
  rw [simpleWord_total A e v hi μ height] at h₂
  have hcl := simpleWord_counts v (-e) height l x
  have hcr := simpleWord_counts v e height r x
  rw [hl] at hcl
  rw [hr] at hcr
  have hcl' : ((ordinarySites x (simpleWord v (-e) l)).length:ℝ)+
      wordExceptions (heightWord height (simpleWord v (-e) l))=n := by exact_mod_cast hcl
  have hcr' : ((ordinarySites x (simpleWord v e r)).length:ℝ)+
      wordExceptions (heightWord height (simpleWord v e r))=n := by exact_mod_cast hcr
  have hlo' := mul_le_mul_of_nonneg_right hlo
    (Nat.cast_nonneg (α := ℝ) (wordExceptions (heightWord height (simpleWord v (-e) l))))
  have hhi' := mul_le_mul_of_nonneg_right hhi
    (Nat.cast_nonneg (α := ℝ) (wordExceptions (heightWord height (simpleWord v e r))))
  have hlμ := congrArg (fun t : ℝ => μ*t) hcl'
  have hrμ := congrArg (fun t : ℝ => μ*t) hcr'
  have hln : (0:ℝ)≤wordExceptions (heightWord height (simpleWord v (-e) l)) := by positivity
  have hrn : (0:ℝ)≤wordExceptions (heightWord height (simpleWord v e r)) := by positivity
  have hlη := mul_le_mul_of_nonneg_left
    (show ((ordinarySites x (simpleWord v (-e) l)).length:ℝ)≤n by linarith) hη
  have hrη := mul_le_mul_of_nonneg_left
    (show ((ordinarySites x (simpleWord v e r)).length:ℝ)≤n by linarith) hη
  exact abs_le.mpr ⟨by nlinarith [hlo',hlμ,hlη],by nlinarith [hhi',hrμ,hrη]⟩

end Game
end
end FiniteRange.Games
