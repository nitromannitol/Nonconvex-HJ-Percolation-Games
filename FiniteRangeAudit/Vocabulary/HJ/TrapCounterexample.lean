import FiniteRangeAudit.Vocabulary.HJ.CauchyEvolution
import FiniteRangeAudit.Vocabulary.HJ.MarkedPoisson
import FiniteRangeAudit.Vocabulary.HJ.Rescaling
import FiniteRangeAudit.Vocabulary.HJ.TrapScales
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/- Copied verbatim from `FiniteRange/HJ/TrapCounterexample.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

noncomputable section

namespace FiniteRange.HJ

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Smooth bounded trap Hamiltonian, Cauchy well-posedness and both
nonconvergent subsequences for all uniformly continuous data on one
event. -/
structure TrapCounterexample (μ : Measure Ω) (H : Ω → Hamiltonian d) (S : Ω → Evolution d) : Prop where
  random : ContinuousRandomField H
  regular : UniformRegularity H
  stationary : Stationary μ H
  finiteRange : FiniteRangeDependence μ H
  rangeBound : ∀ E F : Set (Space d), SeparatedBy (3/4) E F →
    Indep (restrictionSigma H E) (restrictionSigma H F) μ
  smooth : ∀ w, ContDiff ℝ ∞ (Function.uncurry (H w))
  range : ∀ w p x, 0 ≤ H w p x ∧ H w p x ≤ 1
  solves : ∀ w, SolvesCauchy (H w) (S w)
  scaled : ∀ w ε, 0 < ε → SolvesCauchy (rescaledHamiltonian (H w) ε) (rescaledEvolution (S w) ε)
  oscillates : ∀ᵐ w ∂μ,
    Filter.liminf (fun t : ℝ => affineDecrease (S w) t 0 0) atTop = 0 ∧
    Filter.limsup (fun t : ℝ => affineDecrease (S w) t 0 0) atTop = 1
  uniformAffine : ∀ᵐ w ∂μ, ∀ P J η : ℝ, 0 ≤ P → 0 ≤ J → 0 < η →
    ∀ᶠ m : ℕ in atTop, ∀ x p : Space d, ‖x‖ ≤ J*trapTime m → ‖p‖ ≤ P →
      |affineDecrease (S w) (trapTime m) x p-trapOscillator m| ≤ η
  rescaledLipschitz : ∀ᵐ w ∂μ, ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
    ∀ P : ℝ, 0 ≤ P → P ≤ (m:ℝ)-2 → ∀ g : Space d → ℝ, SpatialLipschitz P g →
      ∀ x : Space d, ‖x‖ ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ (m:ℝ) →
        |rescaledEvolution (S w) (trapTime m)⁻¹ t g x-g x+trapOscillator m*t| ≤
          ((m:ℝ)+P)/trapScale m
  alternating : ∀ᵐ w ∂μ, ∀ g : Space d → ℝ, UniformContinuous g →
    ∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
      TendstoUniformlyOn
        (fun (n : ℕ) (z : SpaceTime d) => rescaledEvolution (S w) (trapTime (2*n))⁻¹ z.2 g z.1)
        (fun z => g z.1) atTop {z | ‖z.1‖ ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ T} ∧
      TendstoUniformlyOn
        (fun (n : ℕ) (z : SpaceTime d) => rescaledEvolution (S w) (trapTime (2*n+1))⁻¹ z.2 g z.1)
        (fun z => g z.1-z.2) atTop {z | ‖z.1‖ ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ T}

end FiniteRange.HJ
