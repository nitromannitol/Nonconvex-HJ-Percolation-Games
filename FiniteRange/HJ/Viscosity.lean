import FiniteRange.HJ.Definitions
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

@[simp] theorem jet_apply (p : Space d) (r : ℝ) (z : SpaceTime d) :
    jet p r z = plane p z.1 + r * z.2 := by
  simp [jet, plane, smul_eq_mul]

theorem jet_injective {p q : Space d} {r s : ℝ} (h : jet p r = jet q s) :
    p = q ∧ r = s := by
  have ht := congrArg (fun L : SpaceTime d →L[ℝ] ℝ => L (0, 1)) h
  have hp := congrArg (fun L : SpaceTime d →L[ℝ] ℝ => L (p - q, 0)) h
  simp [plane] at ht hp
  have hz : ⟪p - q, p - q⟫ = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr hp
  exact ⟨sub_eq_zero.mp (inner_self_eq_zero.mp hz), ht⟩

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

/-- A differentiable classical subsolution satisfies the viscosity upper
test inequality. At a contact the two derivatives coincide. -/
theorem subsolution_of_classical {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hD : IsOpen D) (hu : ContinuousOn u D)
    (h : ∀ z ∈ D, ∃ p r, HasFDerivAt u (jet p r) z ∧ r + H p z.1 ≤ 0) :
    IsSubsolution H D u := by
  refine ⟨hu.upperSemicontinuousOn, ?_⟩
  intro z hz φ _ p r hφ hm
  obtain ⟨q, s, hd, hi⟩ := h z hz
  have heq := (hm.isLocalMax (hD.mem_nhds hz)).hasFDerivAt_eq_zero (hd.sub hφ)
  obtain ⟨rfl, rfl⟩ := jet_injective (sub_eq_zero.mp heq)
  exact hi

/-- The analogous lower test for a differentiable classical supersolution. -/
theorem supersolution_of_classical {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} (hD : IsOpen D) (hu : ContinuousOn u D)
    (h : ∀ z ∈ D, ∃ p r, HasFDerivAt u (jet p r) z ∧ 0 ≤ r + H p z.1) :
    IsSupersolution H D u := by
  refine ⟨hu.lowerSemicontinuousOn, ?_⟩
  intro z hz φ _ p r hφ hm
  obtain ⟨q, s, hd, hi⟩ := h z hz
  have heq := (hm.isLocalMin (hD.mem_nhds hz)).hasFDerivAt_eq_zero (hd.sub hφ)
  obtain ⟨rfl, rfl⟩ := jet_injective (sub_eq_zero.mp heq)
  exact hi

/-- The lower affine barrier in D8, for any upper bound on the Hamiltonian
at the fixed slope throughout the domain. -/
theorem affine_lower_subsolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    (hD : IsOpen D) (p : Space d) (b : ℝ)
    (hb : ∀ z ∈ D, H p z.1 ≤ b) :
    IsSubsolution H D (fun z => plane p z.1 - z.2 * b) := by
  have he : (fun z : SpaceTime d => plane p z.1 - z.2 * b) = jet p (-b) := by
    funext z
    simp [jet_apply]
    ring
  rw [he]
  refine subsolution_of_classical hD (jet p (-b)).continuous.continuousOn ?_
  intro z hz
  exact ⟨p, -b, (jet p (-b)).hasFDerivAt, by linarith [hb z hz]⟩

/-- The upper affine barrier in D8, for any lower bound on the Hamiltonian
at the fixed slope throughout the domain. -/
theorem affine_upper_supersolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    (hD : IsOpen D) (p : Space d) (a : ℝ)
    (ha : ∀ z ∈ D, a ≤ H p z.1) :
    IsSupersolution H D (fun z => plane p z.1 - z.2 * a) := by
  have he : (fun z : SpaceTime d => plane p z.1 - z.2 * a) = jet p (-a) := by
    funext z
    simp [jet_apply]
    ring
  rw [he]
  refine supersolution_of_classical hD (jet p (-a)).continuous.continuousOn ?_
  intro z hz
  exact ⟨p, -a, (jet p (-a)).hasFDerivAt, by linarith [ha z hz]⟩

end FiniteRange.HJ
