import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Copied verbatim from `FiniteRange/Games/Bellman.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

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

/-- A minimizing action. -/
def argmin (f : A → ℝ) : A := argmax (fun a => -f a)

def finiteMax (f : A → ℝ) : ℝ := f (argmax f)
def finiteMin (f : A → ℝ) : ℝ := f (argmin f)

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

def evaluation (rule : Rule) (a b : ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n + 1 => G.bellman rule a b (evaluation rule a b n)

def total (rule : Rule) (n : ℕ) : X → ℝ := G.evaluation rule 1 1 n

def average (rule : Rule) (n : ℕ) (x : X) : ℝ := G.total rule n x / (n : ℝ)

def discountTrunc (rule : Rule) (rate : ℝ) (n : ℕ) : X → ℝ :=
  G.evaluation rule rate (1 - rate) n

end Game
end
end FiniteRange.Games
