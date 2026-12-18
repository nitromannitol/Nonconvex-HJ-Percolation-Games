import FiniteRange.Games.Assembly.SpatialCriterion

/-! Reverse the comparison cone when interchanging the players.
No new assumption on the reflected spatial increments is required. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E) (b : Module.Basis ι ℝ E)

theorem spatial_reverse {R : Rate (atTop : Filter ℕ)} (p : E)
    (h : m.Spatial (projectedPotential pos (-p)) (positiveSteps pos b) R) :
    m.reverse.Spatial (projectedPotential pos p) (positiveSteps pos (b.map (LinearEquiv.neg ℝ))) R := by
  intro A hA ε he
  obtain ⟨C,hC,hf⟩ := h A hA ε he
  refine ⟨C,hC,R.mono ?_ hf⟩
  refine Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top μ _)
  rintro ω ⟨x,hx,y,hy,t,hxy,h₁,h₂,hbad⟩
  refine ⟨y,hy,x,hx,t,?_,h₁,h₂,?_⟩
  · intro i
    have hi : 0 ≤ b.coord i (-pos (y-x)) := hxy i
    rwa [← map_neg,neg_sub] at hi
  rw [m.reverse_mean,m.reverse_mean,dist_comm x y] at hbad
  linarith only [hbad]

omit [IsProbabilityMeasure μ] in
theorem spatial_vanish {r : TailKind} {p : X →+ ℝ} {K : Set X}
    (h : m.Spatial p K r.horizons) : m.Spatial p K (vanishing atTop) := by
  intro A hA ε he
  obtain ⟨C,hC,hf⟩ := h A hA ε he
  exact ⟨C,hC,fun _ hδ => TailKind.small.vanish (r:=r) hf tendsto_natCast_atTop_atTop hδ⟩

variable [FiniteDimensional ℝ E] [Fintype ι]

theorem spatial_dense (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
    (h : ∀ p, m.Spatial (projectedPotential pos p) (positiveSteps pos b) (vanishing atTop)) :
    Dense {p | m.LowBall (projectedPotential pos p)} := by
  intro p
  exact subset_closure (m.ordered_low_ball pos b hdist hcover (m.spatial_close pos b (h p)))

end
end FiniteRange.Games.TranslateModel
