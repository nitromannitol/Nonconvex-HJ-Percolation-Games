import FiniteRange.Games.Assembly.StationaryEvent

/-! O2. Positive rank, arbitrary bounded stationary environment.
The only external results here are X14 and X6 on the scalar field laws
at the chosen countably many tilts. -/
open MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}
  (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J) (rule : Rule)
  {M D : ℝ} (hM : 0≤M) (hD : 0<D) (hm : ∀ i j, ‖embed (q i j)‖≤D)
  (hg : Measurable g) (hs : Stationary μ g)
  (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
  (s : Set (moveSpan q)) (hd : Dense s) (hct : s.Countable)

include hM hD hm hg hs hb hd hct in
theorem stationary_max_convergence [Subsingleton J] (j : J) (hn : ∃ i, q i j≠0)
    (hX14 : ∀ p : s, X14Subadditive (μ.map (singletonPositiveField q g j M p.val.val)))
    (hX6 : ∀ p : s, X6Pointwise (μ.map (singletonPositiveField q g j M p.val.val))) :
    ∀ᵐ ω ∂μ, StationaryEvent q g rule D ω :=
  stationary_event q g rule hM hD hm hb hd hct fun p =>
    stationary_max_point q g j hn hM hg hs hb p.val.val rule (hX14 p) (hX6 p)

include hM hD hm hg hs hb hd hct in
theorem stationary_min_convergence [Subsingleton I] (i : I) (hn : ∃ j, q i j≠0)
    (hX14 : ∀ p : s, X14Subadditive (μ.map
      (singletonPositiveField (fun j i => q i j) (reflectedField g) i M (-p.val.val))))
    (hX6 : ∀ p : s, X6Pointwise (μ.map
      (singletonPositiveField (fun j i => q i j) (reflectedField g) i M (-p.val.val)))) :
    ∀ᵐ ω ∂μ, StationaryEvent q g rule D ω :=
  stationary_event q g rule hM hD hm hb hd hct fun p =>
    stationary_min_point q g i hn hM hg hs hb p.val.val rule (hX14 p) (hX6 p)

end
end FiniteRange.Games
