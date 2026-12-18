import FiniteRange.Games.Assembly.SaddleWords

/-! S5. Fix the saddle row or column, according to the direction
of the estimate. Both inequalities hold under all three rules. -/
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def SaddleMargin (q : I → J → Site d) (i : I) (j : J) (p : Space d) (L : ℝ) : Prop :=
  (∀ k, k ≠ i → L ≤ linearPotential p (q k j) - linearPotential p (q i j)) ∧
  (∀ l, l ≠ j → L ≤ linearPotential p (q i j) - linearPotential p (q i l))

theorem saddle_word_bound (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (rule : Rule) (i : I) (j : J) (p : Space d) (m M P : ℝ)
    (hb : ∀ x k l, |g ω x k l| ≤ M) (hp : SaddleMargin q i j p (M+|m|+P))
    (height : Site d →+ ℤ) (n : ℕ) (x : Site d) :
    ∃ w : List (Option (I × J)),
      let sites := ordinarySites x (countedWord (q i j) (Function.uncurry q) w)
      sites.length ≤ n ∧
      |(sampleGame q g ω p).total rule n x-(m-linearPotential p (q i j))*n| +
        P*wordExceptions (heightWord height (countedWord (q i j) (Function.uncurry q) w)) ≤
        |(sites.map fun y => g ω y i j-m).sum| := by
  let G := sampleGame q g ω p
  let H := m-linearPotential p (q i j)
  let T := fun (t : ℕ) y => G.total rule t y-H*t
  let a := fun y => g ω y i j-m
  let pay := fun (t : ℕ) (y : Site d) k l =>
    g ω y k l-linearPotential p (q k l)+G.total rule t (y+q k l)
  have he (t : ℕ) (y : Site d) : G.total rule (t+1) y=matrixValue rule (pay t y) := by
    simp only [Game.total,Game.evaluation,Game.bellman,one_mul]
    rfl
  have step (s : ℝ) (hs : s=1 ∨ s= -1) (t : ℕ) (y : Site d) :
      s*T (t+1) y ≤ s*a y+s*T t (y+q i j) ∨
      ∃ r : I × J, s*T (t+1) y ≤ s*T t (y+Function.uncurry q r)-P := by
    simp only [T,he,Nat.cast_succ,a,H]
    rcases hs with rfl|rfl
    · let k := argmax (fun k => pay t y k j)
      have hu : matrixValue rule (pay t y) ≤
          g ω y k j-linearPotential p (q k j)+G.total rule t (y+q k j) :=
        matrixValue_le_column rule (pay t y) j
      by_cases hk : k=i
      · left
        rw [hk] at hu
        linarith only [hu]
      · refine Or.inr ⟨(k,j),?_⟩
        simp only [Function.uncurry_apply_pair]
        linarith only [hu,hp.1 k hk,(abs_le.mp (hb y k j)).2,neg_le_abs m]
    · let l := argmin (pay t y i)
      have hl : g ω y i l-linearPotential p (q i l)+G.total rule t (y+q i l) ≤
          matrixValue rule (pay t y) := row_le_matrixValue rule (pay t y) i
      by_cases hl' : l=j
      · left
        rw [hl'] at hl
        linarith only [hl]
      · refine Or.inr ⟨(i,l),?_⟩
        simp only [Function.uncurry_apply_pair]
        linarith only [hl,hp.2 l hl',(abs_le.mp (hb y i l)).1,le_abs_self m]
  obtain ⟨s,hs,habs⟩ : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ |T n x|=s*T n x := by
    rcases le_total 0 (T n x) with h|h
    · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg h,one_mul]⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos h,neg_one_mul]⟩
  obtain ⟨w,hw,ht⟩ := deviation_word (q i j) (Function.uncurry q) height
    (fun t y => s*T t y) a s P (by simp [T,Game.total]) (step s hs) n x
  refine ⟨w,hw,?_⟩
  rw [← habs] at ht
  apply ht.trans
  rcases hs with rfl|rfl
  · rw [one_mul]; exact le_abs_self _
  · rw [neg_one_mul]; exact neg_le_abs _

end
end FiniteRange.Games
