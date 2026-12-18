import FiniteRangeAudit.Vocabulary.HJ.Definitions
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/- Copied verbatim from `FiniteRange/HJ/Viscosity.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Set InnerProductSpace
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Space-time coordinates, in spatial and temporal order. -/
abbrev SpaceTime (d : ℕ) := Space d × ℝ

/-- A space-time derivative with momentum `p` and time derivative `r`. -/
def jet (p : Space d) (r : ℝ) : SpaceTime d →L[ℝ] ℝ :=
  (toDual ℝ (Space d) p).comp (ContinuousLinearMap.fst ℝ (Space d) ℝ) +
    r • (ContinuousLinearMap.snd ℝ (Space d) ℝ)

/-- First-order viscosity subsolution on an open space-time domain, with C1
test functions. The local contact and derivative are both taken at the test
point. -/
def IsSubsolution (H : Hamiltonian d) (D : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) : Prop :=
  UpperSemicontinuousOn u D ∧
  ∀ z ∈ D, ∀ φ : SpaceTime d → ℝ, ContDiffAt ℝ 1 φ z →
    ∀ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMaxOn (fun y => u y - φ y) D z → r + H p z.1 ≤ 0

/-- First-order viscosity supersolution with C1 tests from below. -/
def IsSupersolution (H : Hamiltonian d) (D : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) : Prop :=
  LowerSemicontinuousOn u D ∧
  ∀ z ∈ D, ∀ φ : SpaceTime d → ℝ, ContDiffAt ℝ 1 φ z →
    ∀ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMinOn (fun y => u y - φ y) D z → 0 ≤ r + H p z.1

/-- Continuous viscosity solution on an open domain. -/
def IsViscositySolution (H : Hamiltonian d) (D : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) : Prop :=
  ContinuousOn u D ∧ IsSubsolution H D u ∧ IsSupersolution H D u

/-- The positive-time domain for the Cauchy problem. -/
def positiveTime (d : ℕ) : Set (SpaceTime d) := Set.univ ×ˢ Set.Ioi 0

/-- The closed finite time strip, unbounded in space. -/
def closedStrip (d : ℕ) (T : ℝ) : Set (SpaceTime d) := Set.univ ×ˢ Set.Icc 0 T

/-- The Cauchy solution class in S, including the trace at zero and uniform
continuity on every entire finite time strip. -/
def IsCauchySolution (H : Hamiltonian d) (g : Space d → ℝ)
    (u : SpaceTime d → ℝ) : Prop :=
  IsViscositySolution H (positiveTime d) u ∧
  (∀ x, u (x, 0) = g x) ∧
  (∀ T ≥ 0, UniformContinuousOn u (closedStrip d T))

/-- The fast spatial variable of the original equation. -/
def rescaledHamiltonian (H : Hamiltonian d) (ε : ℝ) : Hamiltonian d :=
  fun p x => H p (ε⁻¹ • x)

/-- An evolution represents the Cauchy solution operator when its slices
solve the viscosity problem for every uniformly continuous datum. -/
def SolvesCauchy (H : Hamiltonian d) (S : Evolution d) : Prop :=
  ∀ g : Space d → ℝ, UniformContinuous g →
    IsCauchySolution H g (fun z => S z.2 g z.1)

end FiniteRange.HJ
