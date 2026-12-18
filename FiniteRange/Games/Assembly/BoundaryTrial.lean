import FiniteRange.Games.Assembly.HighObservation
import FiniteRange.Games.Assembly.ExteriorCompact
import FiniteRange.Games.Assembly.SpatialSlab

/-! H9. The common conclusions of the radial and record constructions.
Fix the large ring index before selecting the slope-dependent modulus,
the length exponent and finally the environment. -/
open Filter Set MeasureTheory Real Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

structure Trial (p : E) (b c j α C N L : ℝ) (K : Set X)
    (F : Finset (X →+ ℝ)) (ω : Ω) where
  y : X
  z : X
  R : ℝ
  W : X → ℝ
  center : dist y 0 ≤ 2*(N*exp (L/2))
  range : R ∈ Icc (N*exp (-L)) (N*exp (-L/2))
  ring : m.RingSuccess F (b+1/j) j R y ω
  near : dist z y ≤ 16*m.D*(R/j)
  contact : BoundaryContact (m.game ω) m.rule pos p z W c (α*R)
  modulus : ∀ x, dist x z ≤ R → x-z ∈ K → W x ≤ R/j+C*dist x z

def Supply (p : E) (r : TailKind) (b c A : ℝ) (K : Set X) (radial : Prop) :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ j : ℝ in atTop, ∀ F : Finset (X →+ ℝ), projectedPotential pos p ∈ F →
    ∃ C : ℝ, 0 ≤ C ∧ (radial → 1 ≤ C ∧ C+1 ≤ A) ∧
    ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ P : ℕ → Ω → Prop, (∀ᶠ z in r.horizons.good μ, P z.1 z.2) →
      ∃ᶠ N : ℕ in atTop, ∃ ω, P N ω ∧
        (m.Rings F (b+1/j) j N (r.length ν N) ω →
          Nonempty (m.Trial pos p b c j α C N (r.length ν N) K F ω))

open scoped Classical in
theorem boundary_trial [FiniteDimensional ℝ E] (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {r : TailKind} (hr : m.Prior pos r)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    {p : E} (ha : Active (m.floorLevel pos r) p)
    {b c A : ℝ} {K : Set X} {radial : Prop} (hs : m.Supply pos p r b c A K radial)
    (Q : Finset E) (hp : p ∈ Q) (hl : ∀ q ∈ Q, m.Low pos b q) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ j : ℝ in atTop,
      ∃ C : ℝ, 0 ≤ C ∧ (radial → 1 ≤ C ∧ C+1 ≤ A) ∧
      ∀ u : ℝ, m.floorLevel pos r p < u → ∀ ξ : ℝ, 0 < ξ →
      ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∃ᶠ N : ℕ in atTop, ∃ ω,
        Nonempty (m.Trial pos p b c j α C N (r.length ν N) K
          (Q.image (projectedPotential pos)) ω) ∧
        BoundaryExteriorGood (m.game ω) m.rule pos (m.level pos r) (m.floorLevel pos r)
          p 0 (A+1) ξ (r.start ν N) (exp (3*r.length ν N)) ∧
        m.LateLow pos p u ω ∧ (∀ x i j, |m.g ω x i j| ≤ M) := by
  obtain ⟨α,hα,ht⟩ := hs
  refine ⟨α,hα,?_⟩
  filter_upwards [ht,eventually_ge_atTop 2] with j hj hj'
  obtain ⟨C,hC,hC',hc⟩ := hj (Q.image (projectedPotential pos)) (Finset.mem_image_of_mem _ hp)
  refine ⟨C,hC,hC',?_⟩
  intro u hu ξ hξ
  have hlow := rate_ae r.horizons (m.late_low pos hdist hM h hd ha hu)
  filter_upwards [hc,m.exterior_good pos hdist hM h r p (A+1) hξ,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with ν hν he hν' hu'
  have hring := m.low_rings pos hdist hr hM h hj' hν' hu' Q hl
  let P := fun (N : ℕ) (ω : Ω) => m.Rings (Q.image (projectedPotential pos)) (b+1/j) j
    N (r.length ν N) ω ∧ BoundaryExteriorGood (m.game ω) m.rule pos (m.level pos r)
      (m.floorLevel pos r) p 0 (A+1) ξ (r.start ν N) (exp (3*r.length ν N)) ∧
    m.LateLow pos p u ω ∧ ∀ x i j, |m.g ω x i j| ≤ M
  apply (hν P (hring.and (he.and (hlow.and (rate_ae r.horizons h))))).mono
  rintro N ⟨ω,hω,himp⟩
  exact ⟨ω,himp hω.1,hω.2⟩

end
end FiniteRange.Games.TranslateModel
