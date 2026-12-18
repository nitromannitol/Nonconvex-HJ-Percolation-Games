import FiniteRange.Games.Assembly.ExponentialConclusion
import FiniteRange.Games.SingletonReflect

/-! G1(iv). Each singleton reduction invokes X14 on the actual
nonnegative field law and X15 on the original probability space. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
universe u v
variable {d : ℕ} {I : Type u} {J : Type v} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  (q : I → J → Site d) {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  (hg : StandingHypotheses μ g M) (hD : 1 ≤ D) (hb : ∀ i j, ‖embed (q i j)‖ ≤ D)
  (rule : Rule)

include hg hD hb in
theorem max_only_convergence [Subsingleton J] (j₀ : J) (hmove : ∃ i, q i j₀ ≠ 0)
    (hX14 : ∀ p : moveSpan q, X14Subadditive (μ.map (singletonPositiveField q g j₀ M p.val)))
    (hX15 : X15SelfBounding.{0,u} μ) :
    ∃ w, GameConvergence μ q g rule w D ∧ ExponentialDeviations q μ g rule w := by
  choose w h using fun p : moveSpan q => max_singleton_horizon q g j₀ hmove hg.bound_nonneg
    hg.measurable hg.stationary hg.finiteRange hg.bounded p.val rule (hX14 p) hX15
  exact ⟨w,exponential_convergence q hg hD hb rule (fun p => (h p).1)⟩

include hg hD hb in
theorem min_only_convergence [Subsingleton I] (i₀ : I) (hmove : ∃ j, q i₀ j ≠ 0)
    (hX14 : ∀ p : moveSpan q, X14Subadditive
      (μ.map (singletonPositiveField (fun j i => q i j) (reflectedField g) i₀ M (-p.val))))
    (hX15 : X15SelfBounding.{0,v} μ) :
    ∃ w, GameConvergence μ q g rule w D ∧ ExponentialDeviations q μ g rule w := by
  choose w h using fun p : moveSpan q => min_singleton_horizon q g i₀ hmove hg
    p.val rule (hX14 p) hX15
  exact ⟨w,exponential_convergence q hg hD hb rule (fun p => (h p).1)⟩

end
end FiniteRange.Games
