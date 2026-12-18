import FiniteRangeAudit.Vocabulary.Games.Assembly.DensityLimit
import FiniteRangeAudit.Vocabulary.Games.Assembly.ExponentialConclusion
import FiniteRangeAudit.Vocabulary.Games.Assembly.GameConclusion
import FiniteRangeAudit.Vocabulary.Games.Assembly.LatticeOrders
import FiniteRangeAudit.Vocabulary.Games.Assembly.LineCoordinateTransfer
import FiniteRangeAudit.Vocabulary.Games.RealizedPayoff
import FiniteRangeAudit.Vocabulary.Games.SeparatedRank
import FiniteRangeAudit.Vocabulary.Games.SingletonReflect
import FiniteRangeAudit.Vocabulary.Shared.GameNonconvergence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Lattice

/-!
# Theorems 1.1 and 1.2 and Corollary 1.3 of the percolation games paper, restated for the comparator

This file and the files it imports, under `FiniteRangeAudit/Vocabulary/`, depend only on
Mathlib. They copy, verbatim and file by file, every definition of the library `FiniteRange`
that the statements below use, together with the few instances needed to read them. The
statements are copied from the files of `FiniteRange/Games/Assembly/` and
`FiniteRange/Shared/GameNonconvergence.lean` named before each one, with `sorry` in place of
the proofs.

The comparator (https://github.com/leanprover/comparator) checks that every definition used
in these statements is identical here and in the library, that the library proves the
statements with no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, and that the
Lean kernel and the independent nanoda kernel accept the proofs.

The outside results that the paper cites are hypotheses of the statements: `X6Pointwise`,
`X14Subadditive`, `X15SelfBounding`, `X10CriticalRectangles` and `X12CrossingUpper` (see the
README).
-/

namespace FiniteRange.Games

/-! ## Theorem 1.1 -/

/-! `FiniteRange/Games/Assembly/Visits.lean` -/
section
open MeasureTheory
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- **Theorem 1.1 (i).** If one player can force a visit to every site of the move lattice in
expected time linear in the distance (`LinearVisits`), both evaluations converge to the same
deterministic limit, with the uniformity and deviation bounds of the paper. The pointwise
ergodic theorem is a hypothesis in rank one only. -/
theorem visit_convergence (q : I→J→Site d)
    {g : Ω→PayoffField (Site d) I J} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D)
    (rule : Rule) (hr : 0 < Module.finrank ℝ (moveSpan q))
    {C : ℝ} (hC : 0≤C) (hf : LinearVisits q rule C)
    (hX6 : ∀ h : Module.finrank ℝ (moveSpan q)=1, ∀ origin,
      X6Pointwise (μ.map (lineField q (rankOneCoordinates q h) origin g))) :
    ∃ v, GameConvergence μ q g rule v D ∧ StrongDeviations μ q g rule v :=
  sorry

end

/-! `FiniteRange/Games/Assembly/PathwiseVisits.lean` -/
noncomputable section
variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
/-- **Theorem 1.1 (i), last sentence.** A pathwise bound for every order sequence under one
nonanticipating visiting policy gives `LinearVisits`. -/
theorem linearVisits_of_pathwise (q : I→J→Site d) (rule : Rule) (C : ℝ)
    (h : let G := latticeGame q (fun _ _ _ => 0)
      (∀ x y, y-x∈moveGroup q → ∃ min : MinPolicy I J, ∀ max : MaxPolicy I J,
        ∀ n : ℕ, ∀ orders : Fin n→Bool,
        (G.visitGame y).realizedPayoff 1 1 n (max.truncate n) (min.truncate n) orders x≤C*dist (embed x) (embed y)) ∨
      (∀ x y, y-x∈moveGroup q → ∃ max : MaxPolicy I J, ∀ min : MinPolicy I J,
        ∀ n : ℕ, ∀ orders : Fin n→Bool,
        (G.visitGame y).realizedPayoff 1 1 n (max.truncate n) (min.truncate n) orders x≤C*dist (embed x) (embed y))) :
    LinearVisits q rule C :=
  sorry

end

/-! `FiniteRange/Games/Assembly/HigherRank.lean` -/
section
open MeasureTheory
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- **Theorem 1.1 (ii).** Each player chooses the sign of a separate displacement, `u` for Max
and `v` for Min, with `u` and `v` linearly independent. -/
theorem separate_signs (u v : Site d) (hlin : LinearIndependent ℝ (separatedAxes u v))
    {g : Ω → PayoffField (Site d) Bool Bool} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D)
    (hb : ∀ i j, ‖embed (separatedMoves u v i j)‖ ≤ D) (rule : Rule) :
    ∃ h, GameConvergence μ (separatedMoves u v) g rule h D ∧
      StrongDeviations μ (separatedMoves u v) g rule h :=
  sorry

end
end

/-! `FiniteRange/Games/Assembly/OrientedLimit.lean` -/
section
open MeasureTheory
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- **Theorem 1.1 (iii).** Every move increases a fixed integer linear functional. -/
theorem oriented_convergence (q : I → J → Site d) (u : Site d)
    (hstep : ∀ i j, 1 ≤ integerDot u (q i j))
    {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
    (rule : Rule) :
    ∃ v, GameConvergence μ q g rule v D ∧ ExponentialDeviations q μ g rule v :=
  sorry

end
end

/-! `FiniteRange/Games/Assembly/SingletonLimit.lean` -/
section
open MeasureTheory
noncomputable section
universe u v
variable {d : ℕ} {I : Type u} {J : Type v} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  (q : I → J → Site d) {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule)

include hg hD hb in
/-- **Theorem 1.1 (iv), Min has one action.** The subadditive ergodic theorem and the
self-bounding concentration inequality are hypotheses. -/
theorem max_only_convergence [Subsingleton J] (j₀ : J) (hmove : ∃ i, q i j₀ ≠ 0)
    (hX14 : ∀ p : moveSpan q, X14Subadditive (μ.map (singletonPositiveField q g j₀ M p.val)))
    (hX15 : X15SelfBounding.{0,u} μ) :
    ∃ w, GameConvergence μ q g rule w D ∧ ExponentialDeviations q μ g rule w :=
  sorry

include hg hD hb in
/-- **Theorem 1.1 (iv), Max has one action.** -/
theorem min_only_convergence [Subsingleton I] (i₀ : I) (hmove : ∃ j, q i₀ j ≠ 0)
    (hX14 : ∀ p : moveSpan q, X14Subadditive
      (μ.map (singletonPositiveField (fun j i => q i j) (reflectedField g) i₀ M (-p.val))))
    (hX15 : X15SelfBounding.{0,v} μ) :
    ∃ w, GameConvergence μ q g rule w D ∧ ExponentialDeviations q μ g rule w :=
  sorry

end
end

/-! ## Corollary 1.3, `FiniteRange/Games/Assembly/Benchmarks.lean` -/
section
noncomputable section

/-- **Corollary 1.3.** In the planar Bernoulli game (Max moves vertically, Min horizontally,
payment `1{ξ(x) ≤ θ}` for independent uniform `ξ`), both evaluations converge on one event
for every density, tilt, start and announcement rule. -/
theorem bernoulli_benchmark :
    ∃ v, DensityConclusion (uniformLabels (Site 2)) benchmarkMoves densityField v :=
  sorry

end
end

end FiniteRange.Games

/-! ## Theorem 1.2, `FiniteRange/Shared/GameNonconvergence.lean` -/
open Filter MeasureTheory
namespace FiniteRange.Games.Counterexample

variable {p : unitInterval} {w : ℕ → ℕ}

/-- **Theorem 1.2, dimension two.** Given the two critical oriented percolation inputs at a
parameter `p` with widths `w`, the planar game with four actions for Max and eight for Min has
i.i.d. site payoffs in `[0, 1]`, all signed coordinate steps, and values that oscillate between
`1/2` and `1` (`CounterexampleAt`). -/
theorem planar_nonconvergence (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w) :
    Fintype.card Row = 4 ∧ Fintype.card Column = 8 ∧ CounterexampleAt p planarGame :=
  sorry

/-- **Theorem 1.2, dimension `n + 2`.** -/
theorem game_nonconvergence (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (n : ℕ) : CounterexampleAt p (extendedGame n) :=
  sorry

end FiniteRange.Games.Counterexample
