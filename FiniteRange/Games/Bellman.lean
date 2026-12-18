import FiniteRange.Games.Payoff
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## S1: finite game operators for the three announcement rules

All arguments here apply to an arbitrary fixed environment. The two finite
action spaces need not carry any probability law.
-/

namespace FiniteRange.Games

noncomputable section

variable {A : Type*} [Fintype A] [Nonempty A]

/-- A maximizing action for a finite nonempty list of payments. -/
def argmax (f : A → ℝ) : A :=
  Classical.choose (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)

theorem le_argmax (f : A → ℝ) (a : A) : f a ≤ f (argmax f) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)).2 a (Finset.mem_univ a)

/-- A minimizing action. -/
def argmin (f : A → ℝ) : A := argmax (fun a => -f a)

theorem argmin_le (f : A → ℝ) (a : A) : f (argmin f) ≤ f a := by
  have h := le_argmax (fun a => -f a) a
  exact neg_le_neg_iff.mp h

def finiteMax (f : A → ℝ) : ℝ := f (argmax f)
def finiteMin (f : A → ℝ) : ℝ := f (argmin f)

theorem le_finiteMax (f : A → ℝ) (a : A) : f a ≤ finiteMax f := le_argmax f a
theorem finiteMin_le (f : A → ℝ) (a : A) : finiteMin f ≤ f a := argmin_le f a

theorem finiteMax_le (f : A → ℝ) (c : ℝ) (h : ∀ a, f a ≤ c) : finiteMax f ≤ c :=
  h (argmax f)

theorem le_finiteMin (f : A → ℝ) (c : ℝ) (h : ∀ a, c ≤ f a) : c ≤ finiteMin f :=
  h (argmin f)

theorem finiteMax_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : finiteMax f ≤ finiteMax g :=
  finiteMax_le _ _ (fun a => (h a).trans (le_finiteMax g a))

theorem finiteMin_mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : finiteMin f ≤ finiteMin g :=
  le_finiteMin _ _ (fun a => (finiteMin_le f a).trans (h a))

theorem finiteMax_affine (s c : ℝ) (hs : 0 ≤ s) (f : A → ℝ) :
    finiteMax (fun a => s * f a + c) = s * finiteMax f + c := by
  apply le_antisymm
  · exact finiteMax_le _ _ (fun a => add_le_add_left (mul_le_mul_of_nonneg_left (le_finiteMax f a) hs) c)
  · exact le_finiteMax (fun a => s * f a + c) (argmax f)

theorem finiteMin_affine (s c : ℝ) (hs : 0 ≤ s) (f : A → ℝ) :
    finiteMin (fun a => s * f a + c) = s * finiteMin f + c := by
  apply le_antisymm
  · exact finiteMin_le (fun a => s * f a + c) (argmin f)
  · exact le_finiteMin _ _ (fun a => add_le_add_left (mul_le_mul_of_nonneg_left (finiteMin_le f a) hs) c)

@[simp] theorem finiteMax_const (c : ℝ) : finiteMax (fun _ : A => c) = c := rfl
@[simp] theorem finiteMin_const (c : ℝ) : finiteMin (fun _ : A => c) = c := rfl

theorem finiteMax_neg (f : A → ℝ) : finiteMax (fun a => -f a) = -finiteMin f := rfl

theorem finiteMin_neg (f : A → ℝ) : finiteMin (fun a => -f a) = -finiteMax f := by
  apply le_antisymm
  · exact finiteMin_le (fun a => -f a) (argmax f)
  · exact le_finiteMin _ _ (fun a => neg_le_neg (le_finiteMax f a))

/-- In each fixed order, the first player selects an action and the second
player observes that action. The fair rule draws the order publicly. -/
inductive Rule
  | maxFirst
  | minFirst
  | fair
  deriving DecidableEq

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def maxFirstValue (pay : I → J → ℝ) : ℝ :=
  finiteMax (fun i => finiteMin (pay i))

def minFirstValue (pay : I → J → ℝ) : ℝ :=
  finiteMin (fun j => finiteMax (fun i => pay i j))

/-- Backward induction within the turn, with the fair public coin averaged
before either player chooses an action. -/
def matrixValue (rule : Rule) (pay : I → J → ℝ) : ℝ :=
  match rule with
  | .maxFirst => maxFirstValue pay
  | .minFirst => minFirstValue pay
  | .fair => (maxFirstValue pay + minFirstValue pay) / 2

theorem maxFirstValue_le_minFirstValue (pay : I → J → ℝ) :
    maxFirstValue pay ≤ minFirstValue pay := by
  apply le_finiteMin
  intro j
  apply finiteMax_le
  intro i
  exact (finiteMin_le (pay i) j).trans (le_finiteMax (fun i => pay i j) i)

theorem matrixValue_mono (rule : Rule) {f g : I → J → ℝ}
    (h : ∀ i j, f i j ≤ g i j) : matrixValue rule f ≤ matrixValue rule g := by
  have h₁ : maxFirstValue f ≤ maxFirstValue g :=
    finiteMax_mono (fun i => finiteMin_mono (h i))
  have h₂ : minFirstValue f ≤ minFirstValue g :=
    finiteMin_mono (fun j => finiteMax_mono (fun i => h i j))
  cases rule <;> simp only [matrixValue]
  · exact h₁
  · exact h₂
  · linarith

/-- A complete column choice bounds the payoff from above in every order. -/
theorem matrixValue_le_column (rule : Rule) (pay : I → J → ℝ) (j : J) :
    matrixValue rule pay ≤ finiteMax (fun i => pay i j) := by
  have h₂ : minFirstValue pay ≤ finiteMax (fun i => pay i j) :=
    finiteMin_le _ j
  have h₁ := (maxFirstValue_le_minFirstValue pay).trans h₂
  cases rule <;> simp only [matrixValue]
  · exact h₁
  · exact h₂
  · linarith

/-- A complete row choice bounds the payoff from below in every order. -/
theorem row_le_matrixValue (rule : Rule) (pay : I → J → ℝ) (i : I) :
    finiteMin (pay i) ≤ matrixValue rule pay := by
  have h₁ : finiteMin (pay i) ≤ maxFirstValue pay := le_finiteMax (fun i => finiteMin (pay i)) i
  have h₂ := h₁.trans (maxFirstValue_le_minFirstValue pay)
  cases rule <;> simp only [matrixValue]
  · exact h₁
  · exact h₂
  · linarith

theorem matrixValue_affine (rule : Rule) (s c : ℝ) (hs : 0 ≤ s) (pay : I → J → ℝ) :
    matrixValue rule (fun i j => s * pay i j + c) = s * matrixValue rule pay + c := by
  have h₁ : maxFirstValue (fun i j => s * pay i j + c) = s * maxFirstValue pay + c := by
    unfold maxFirstValue
    simp only [finiteMin_affine s c hs, finiteMax_affine s c hs]
  have h₂ : minFirstValue (fun i j => s * pay i j + c) = s * minFirstValue pay + c := by
    unfold minFirstValue
    simp only [finiteMax_affine s c hs, finiteMin_affine s c hs]
  cases rule <;> simp only [matrixValue, h₁, h₂]
  ring

@[simp] theorem matrixValue_const (rule : Rule) (c : ℝ) :
    matrixValue rule (fun (_ : I) (_ : J) => c) = c := by
  cases rule <;> simp [matrixValue, maxFirstValue, minFirstValue] <;> ring

theorem matrixValue_add_const (rule : Rule) (pay : I → J → ℝ) (c : ℝ) :
    matrixValue rule (fun i j => pay i j + c) = matrixValue rule pay + c := by
  simpa only [one_mul] using matrixValue_affine rule 1 c zero_le_one pay

theorem matrixValue_abs_sub_le (rule : Rule) {f g : I → J → ℝ} {C : ℝ}
    (h : ∀ i j, |f i j - g i j| ≤ C) :
    |matrixValue rule f - matrixValue rule g| ≤ C := by
  -- Use the upper and lower entrywise comparisons, written with added constants.
  have hupper : matrixValue rule f ≤ matrixValue rule g + C := by
    rw [← matrixValue_add_const]
    apply matrixValue_mono
    intro i j
    linarith [(abs_le.mp (h i j)).2]
  have hlower : matrixValue rule g ≤ matrixValue rule f + C := by
    rw [← matrixValue_add_const]
    apply matrixValue_mono
    intro i j
    linarith [(abs_le.mp (h i j)).1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def Rule.reflect : Rule → Rule
  | .maxFirst => .minFirst
  | .minFirst => .maxFirst
  | .fair => .fair

theorem matrixValue_reflect (rule : Rule) (pay : I → J → ℝ) :
    matrixValue rule.reflect (fun j i => -pay i j) = -matrixValue rule pay := by
  cases rule <;>
    simp only [Rule.reflect, matrixValue, maxFirstValue, minFirstValue,
      finiteMax_neg, finiteMin_neg]
  ring

/-- An environment with deterministic moves, and a reward at every action leaf.
The lattice model is the specialization `next x i j = x + q i j`. -/
structure Game (X I J : Type*) where
  reward : X → I → J → ℝ
  next : X → I → J → X

namespace Game

variable {X : Type*} (G : Game X I J)

/-- Bellman operator with current reward weight `a` and continuation weight
`b`. For totals use `a = b = 1`; for discounts use `a = λ, b = 1-λ`. -/
def bellman (rule : Rule) (a b : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  matrixValue rule (fun i j => a * G.reward x i j + b * f (G.next x i j))

def T (rule : Rule) : (X → ℝ) → X → ℝ := G.bellman rule 1 1

def evaluation (rule : Rule) (a b : ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n + 1 => G.bellman rule a b (evaluation rule a b n)

def total (rule : Rule) (n : ℕ) : X → ℝ := G.evaluation rule 1 1 n

def average (rule : Rule) (n : ℕ) (x : X) : ℝ := G.total rule n x / (n : ℝ)

def discountTrunc (rule : Rule) (rate : ℝ) (n : ℕ) : X → ℝ :=
  G.evaluation rule rate (1 - rate) n

@[simp] theorem evaluation_zero (rule : Rule) (a b : ℝ) (x : X) :
    G.evaluation rule a b 0 x = 0 := rfl

@[simp] theorem evaluation_succ (rule : Rule) (a b : ℝ) (n : ℕ) :
    G.evaluation rule a b (n + 1) = G.bellman rule a b (G.evaluation rule a b n) := rfl

theorem evaluation_iterate (rule : Rule) (a b : ℝ) (n : ℕ) :
    G.evaluation rule a b n = (G.bellman rule a b)^[n] (fun _ => 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evaluation_succ, ih, Function.iterate_succ_apply']

theorem bellman_mono (rule : Rule) (a b : ℝ) (hb : 0 ≤ b) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) (x : X) :
    G.bellman rule a b f x ≤ G.bellman rule a b g x :=
  matrixValue_mono rule (fun i j => add_le_add_right
    (mul_le_mul_of_nonneg_left (h (G.next x i j)) hb) _)

theorem bellman_add_const (rule : Rule) (a b c : ℝ) (f : X → ℝ) (x : X) :
    G.bellman rule a b (fun y => f y + c) x = G.bellman rule a b f x + b * c := by
  unfold bellman
  rw [← matrixValue_add_const]
  congr 1
  funext i j
  ring

theorem bellman_abs_sub_le (rule : Rule) (a b : ℝ) (hb : 0 ≤ b)
    {f g : X → ℝ} {C : ℝ} (x : X)
    (h : ∀ i j, |f (G.next x i j) - g (G.next x i j)| ≤ C) :
    |G.bellman rule a b f x - G.bellman rule a b g x| ≤ b * C := by
  apply matrixValue_abs_sub_le
  intro i j
  rw [show a * G.reward x i j + b * f (G.next x i j) -
    (a * G.reward x i j + b * g (G.next x i j)) =
    b * (f (G.next x i j) - g (G.next x i j)) by ring, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (h i j) hb

/-- Reflect the game by interchanging the players and negating the reward. -/
def reflect : Game X J I where
  reward x j i := -G.reward x i j
  next x j i := G.next x i j

theorem bellman_reflect (rule : Rule) (a b : ℝ) (f : X → ℝ) (x : X) :
    G.reflect.bellman rule.reflect a b (fun y => -f y) x =
      -G.bellman rule a b f x := by
  change matrixValue rule.reflect (fun j i =>
      a * -G.reward x i j + b * -f (G.next x i j)) = _
  rw [show (fun j i => a * -G.reward x i j + b * -f (G.next x i j)) =
      (fun j i => -(a * G.reward x i j + b * f (G.next x i j))) by
    funext j i
    ring]
  exact matrixValue_reflect rule _

theorem evaluation_reflect (rule : Rule) (a b : ℝ) (n : ℕ) (x : X) :
    G.reflect.evaluation rule.reflect a b n x = -G.evaluation rule a b n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evaluation_succ, evaluation_succ, funext ih]
    exact G.bellman_reflect rule a b _ x

end Game
end
end FiniteRange.Games
