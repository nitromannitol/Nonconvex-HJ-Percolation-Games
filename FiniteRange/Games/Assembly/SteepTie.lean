import FiniteRange.Games.Affine

/-! L9's steep-height reduction. Lexicographic optimization first chooses
the displacement and then optimizes the payment among displacement ties.
The finite tie sets depend only on the fixed move array. -/
namespace FiniteRange.Games
noncomputable section

variable {A : Type*} [Fintype A] [Nonempty A]

def minMove (q : A → ℤ) : ℤ := q (argmin fun a => (q a:ℝ))
def maxMove (q : A → ℤ) : ℤ := q (argmax fun a => (q a:ℝ))

theorem minMove_le (q : A → ℤ) (a : A) : minMove q ≤ q a := by
  exact_mod_cast argmin_le (fun a => (q a:ℝ)) a

theorem le_maxMove (q : A → ℤ) (a : A) : q a ≤ maxMove q := by
  exact_mod_cast le_argmax (fun a => (q a:ℝ)) a

/-- The extremal payment among all actions realizing the minimum move. -/
def minTie (q : A → ℤ) (g : A → ℝ) : ℝ := by
  classical
  letI : Nonempty {a : A // q a=minMove q} := ⟨⟨argmin (fun a => (q a:ℝ)),rfl⟩⟩
  exact finiteMin (fun a : {a : A // q a=minMove q} => g a.val)

/-- The extremal payment among all actions realizing the maximum move. -/
def maxTie (q : A → ℤ) (g : A → ℝ) : ℝ := by
  classical
  letI : Nonempty {a : A // q a=maxMove q} := ⟨⟨argmax (fun a => (q a:ℝ)),rfl⟩⟩
  exact finiteMax (fun a : {a : A // q a=maxMove q} => g a.val)

theorem minTie_spec (q : A → ℤ) (g : A → ℝ) :
    (∃ a, q a=minMove q ∧ g a=minTie q g) ∧ ∀ a, q a=minMove q → minTie q g ≤ g a := by
  classical
  letI : Nonempty {a : A // q a=minMove q} := ⟨⟨argmin (fun a => (q a:ℝ)),rfl⟩⟩
  let a := argmin (fun a : {a : A // q a=minMove q} => g a.val)
  exact ⟨⟨a.val,a.property,rfl⟩,fun a ha => finiteMin_le _ (⟨a,ha⟩ : {a : A // q a=minMove q})⟩

theorem maxTie_spec (q : A → ℤ) (g : A → ℝ) :
    (∃ a, q a=maxMove q ∧ g a=maxTie q g) ∧ ∀ a, q a=maxMove q → g a ≤ maxTie q g := by
  classical
  letI : Nonempty {a : A // q a=maxMove q} := ⟨⟨argmax (fun a => (q a:ℝ)),rfl⟩⟩
  let a := argmax (fun a : {a : A // q a=maxMove q} => g a.val)
  exact ⟨⟨a.val,a.property,rfl⟩,fun a ha => le_finiteMax (fun a : {a : A // q a=maxMove q} => g a.val) (⟨a,ha⟩ : {a : A // q a=maxMove q})⟩

theorem steep_strict (Φ : ℤ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hΦ : ∀ z, 2*M < Φ z-Φ (z+1)) {x y : ℤ} (hxy : x<y) :
    Φ y+2*M < Φ x := by
  have ha : StrictAnti Φ := strictAnti_int_of_succ_lt (fun z => by linarith [hΦ z])
  have hh := ha.antitone (show x+1≤y by omega)
  linarith [hΦ x]

theorem min_steep (q : A → ℤ) (g : A → ℝ) (Φ : ℤ → ℝ) (x : ℤ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ a, |g a| ≤ M) (hΦ : ∀ z, 2*M < Φ z-Φ (z+1)) :
    finiteMin (fun a => g a-Φ (x+q a)) = minTie q g-Φ (x+minMove q) := by
  obtain ⟨⟨a,ha,ha'⟩,hmin⟩ := minTie_spec q g
  have h₁ := finiteMin_le (fun a => g a-Φ (x+q a)) a
  rw [ha,ha'] at h₁
  refine le_antisymm h₁ (le_finiteMin _ _ fun b => ?_)
  rcases eq_or_lt_of_le (minMove_le q b) with he | ht
  · rw [← he]
    exact sub_le_sub_right (hmin b he.symm) _
  · have h := steep_strict Φ hM hΦ (show x+minMove q<x+q b by omega)
    linarith [(abs_le.mp (hg a)).2,(abs_le.mp (hg b)).1]

theorem max_steep (q : A → ℤ) (g : A → ℝ) (Φ : ℤ → ℝ) (x : ℤ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ a, |g a| ≤ M) (hΦ : ∀ z, 2*M < Φ z-Φ (z+1)) :
    finiteMax (fun a => g a-Φ (x+q a)) = maxTie q g-Φ (x+maxMove q) := by
  obtain ⟨⟨a,ha,ha'⟩,hmax⟩ := maxTie_spec q g
  have h₁ := le_finiteMax (fun a => g a-Φ (x+q a)) a
  rw [ha,ha'] at h₁
  refine le_antisymm (finiteMax_le _ _ fun b => ?_) h₁
  rcases eq_or_lt_of_le (le_maxMove q b) with he | ht
  · rw [he]
    exact sub_le_sub_right (hmax b he) _
  · have h := steep_strict Φ hM hΦ (show x+q b<x+maxMove q by omega)
    linarith [(abs_le.mp (hg b)).2,(abs_le.mp (hg a)).1]

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def maxFirstMove (q : I → J → ℤ) := maxMove (fun i => minMove (q i))
def minFirstMove (q : I → J → ℤ) := minMove (fun j => maxMove (fun i => q i j))
def maxFirstTie (q : I → J → ℤ) (g : I → J → ℝ) :=
  maxTie (fun i => minMove (q i)) (fun i => minTie (q i) (g i))
def minFirstTie (q : I → J → ℤ) (g : I → J → ℝ) :=
  minTie (fun j => maxMove (fun i => q i j)) (fun j => maxTie (fun i => q i j) (fun i => g i j))

def fairTie (q : I → J → ℤ) (g : I → J → ℝ) := (maxFirstTie q g+minFirstTie q g)/2

/-- Both order values use exactly the displacement optimum and tie
payments once all unit downward height differences exceed 2M. -/
theorem fair_steep_identity (q : I → J → ℤ) (g : ℤ → I → J → ℝ) (Φ : ℤ → ℝ)
    (x : ℤ) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x i j, |g x i j| ≤ M)
    (hΦ : ∀ z, 2*M < Φ z-Φ (z+1)) {a : ℤ}
    (hu : maxFirstMove q = -a) (hv : minFirstMove q=a) :
    (latticeGame q g).S .fair Φ x = (Φ (x-a)+Φ (x+a))/2-fairTie q (g x) := by
  have h₁ : maxFirstValue (fun i j => g x i j-Φ (x+q i j)) =
      maxFirstTie q (g x)-Φ (x+maxFirstMove q) := by
    unfold maxFirstValue
    have he : (fun i => finiteMin (fun j => g x i j-Φ (x+q i j))) =
        fun i => minTie (q i) (g x i)-Φ (x+minMove (q i)) :=
      funext fun i => min_steep (q i) (g x i) Φ x hM (hg x i) hΦ
    rw [he]
    apply max_steep _ _ Φ x hM _ hΦ
    intro i
    obtain ⟨⟨j,_,h⟩,_⟩ := minTie_spec (q i) (g x i)
    rw [← h]
    exact hg x i j
  have h₂ : minFirstValue (fun i j => g x i j-Φ (x+q i j)) =
      minFirstTie q (g x)-Φ (x+minFirstMove q) := by
    unfold minFirstValue
    have he : (fun j => finiteMax (fun i => g x i j-Φ (x+q i j))) =
        fun j => maxTie (fun i => q i j) (fun i => g x i j)-Φ (x+maxMove (fun i => q i j)) :=
      funext fun j => max_steep (fun i => q i j) (fun i => g x i j) Φ x hM (fun i => hg x i j) hΦ
    rw [he]
    apply min_steep _ _ Φ x hM _ hΦ
    intro j
    obtain ⟨⟨i,_,h⟩,_⟩ := maxTie_spec (fun i => q i j) (fun i => g x i j)
    rw [← h]
    exact hg x i j
  change -matrixValue .fair (fun i j => 1*g x i j+1* -Φ (x+q i j)) = _
  simp only [one_mul,← sub_eq_add_neg,matrixValue]
  rw [h₁,h₂,hu,hv,← sub_eq_add_neg,fairTie]
  ring

end
end FiniteRange.Games
