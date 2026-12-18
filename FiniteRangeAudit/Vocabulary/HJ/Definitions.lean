import FiniteRangeAudit.Vocabulary.HJ.Decrease
import Mathlib.Analysis.InnerProductSpace.PiL2

/- Copied verbatim from `FiniteRange/HJ/Definitions.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace

/-- The spatial and momentum space in dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A deterministic Hamiltonian, with momentum as its first argument. -/
abbrev Hamiltonian (d : ℕ) := Space d → Space d → ℝ

/-- An evolution at nonnegative times acting on initial data on the whole space. -/
abbrev Evolution (d : ℕ) := ℝ → (Space d → ℝ) → Space d → ℝ

/-- The affine initial datum through the origin with slope `p`. -/
def plane {d : ℕ} (p x : Space d) : ℝ := ⟪p, x⟫

/-- The slope-dependent decrease at the given space-time point. -/
def affineDecrease {d : ℕ} (S : Evolution d) (t : ℝ) (x p : Space d) : ℝ :=
  decrease t (plane p x) (S t (plane p) x)

/-- The spatial Lipschitz estimate, with a real-valued bound. -/
def SpatialLipschitz {d : ℕ} (L : ℝ) (g : Space d → ℝ) : Prop :=
  ∀ x y, |g x - g y| ≤ L * ‖x - y‖

/-- A modulus of continuity on nonnegative radii. -/
structure Modulus where
  toFun : ℝ → ℝ
  nonneg : ∀ r ≥ 0, 0 ≤ toFun r
  mono : MonotoneOn toFun (Set.Ici 0)
  atZero : toFun 0 = 0
  continuousAtZero : ContinuousAt toFun 0

instance : CoeFun Modulus (fun _ => ℝ → ℝ) := ⟨Modulus.toFun⟩

/-- (H1), with deterministic momentum Lipschitz and spatial modulus bounds
uniform in the environment and in the spatial variables. -/
def UniformRegularity {d : ℕ} {Ω : Type*} (H : Ω → Hamiltonian d) : Prop :=
  ∀ P ≥ (1 : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∃ θ : Modulus,
    (∀ ω x p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
      |H ω p x - H ω q x| ≤ C * ‖p - q‖) ∧
    (∀ ω x y p, ‖p‖ ≤ P → |H ω p x - H ω p y| ≤ θ ‖x - y‖)

/-- The variant of (H1) allowing a deterministic momentum modulus on each ball. -/
def UniformMomentumModulus {d : ℕ} {Ω : Type*} (H : Ω → Hamiltonian d) : Prop :=
  ∀ P ≥ (1 : ℝ), ∃ θp θx : Modulus,
    (∀ ω x p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
      |H ω p x - H ω q x| ≤ θp ‖p - q‖) ∧
    (∀ ω x y p, ‖p‖ ≤ P → |H ω p x - H ω p y| ≤ θx ‖x - y‖)

/-- (H2), uniform coercivity. -/
def UniformCoercivity {d : ℕ} {Ω : Type*} (H : Ω → Hamiltonian d) : Prop :=
  ∀ a : ℝ, ∃ R : ℝ, 0 ≤ R ∧ ∀ ω p x, R ≤ ‖p‖ → a ≤ H ω p x

end FiniteRange.HJ
