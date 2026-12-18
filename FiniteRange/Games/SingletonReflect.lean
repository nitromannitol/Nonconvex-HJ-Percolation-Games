import FiniteRange.Games.SingletonHorizon

/-! O2: reflection transports the actual singleton Max game to the
active Max model, including both sequential orders and the fair rule. -/

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

universe u v

variable {Ω : Type*} {I : Type u} {J : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def reflectedField (g : Ω → PayoffField (Site d) I J) : Ω → PayoffField (Site d) J I :=
  fun ω x j i => -g ω x i j

theorem reflectedField_standing (g : Ω → PayoffField (Site d) I J) {M : ℝ}
    (h : StandingHypotheses μ g M) : StandingHypotheses μ (reflectedField g) M := by
  let f : SiteVector I J → SiteVector J I := fun a j i => -a i j
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_pi_iff.mpr
    intro i
    have he : Measurable (fun a : SiteVector I J => a i j) := (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact he.neg
  refine ⟨h.bound_nonneg,transformField_measurable f hf g h.measurable,?_,
    transformField_stationary f hf g h.measurable h.stationary,
    transformField_finiteRange f hf g _ h.finiteRange⟩
  filter_upwards [h.bounded] with ω hω x j i
  simpa [reflectedField] using hω x i j

theorem sampleGame_reflected (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p : Space d) :
    sampleGame (fun j i => q i j) (reflectedField g) ω (-p)=(sampleGame q g ω p).reflect := by
  simp only [sampleGame,Game.reflect,reflectedField]
  congr 1
  funext x j i
  have he : linearPotential (-p) (q i j)= -linearPotential p (q i j) := by
    change ⟪-p,embed (q i j)⟫= -⟪p,embed (q i j)⟫
    rw [inner_neg_left]
  rw [he]
  ring

theorem min_singleton_horizon [Subsingleton I] (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (i₀ : I) (hmove : ∃ j, q i₀ j≠0) {M : ℝ} (hs : StandingHypotheses μ g M)
    (p : Space d) (rule : Rule)
    (hX14 : X14Subadditive (μ.map (singletonPositiveField (fun j i => q i j) (reflectedField g) i₀ M (-p))))
    (hX15 : X15SelfBounding.{0,v} μ) :
    ∃ h : ℝ,
      (∀ ε>0, ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-h|}≤C*Real.exp (-c*n)) ∧
      (∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
        dist (embed x) 0≤D*n → |(sampleGame q g ω p).average rule n x-h|≤ε) := by
  have hs' := reflectedField_standing g hs
  obtain ⟨h,ht,ha⟩ := max_singleton_horizon (fun j i => q i j) (reflectedField g)
    i₀ hmove hs'.bound_nonneg hs'.measurable hs'.stationary hs'.finiteRange hs'.bounded (-p) rule.reflect hX14 hX15
  have he (ω : Ω) (n : ℕ) (x : Site d) :
      |(sampleGame (fun j i => q i j) (reflectedField g) ω (-p)).average rule.reflect n x-h|=
      |(sampleGame q g ω p).average rule n x-(-h)| := by
    rw [sampleGame_reflected]
    simp only [Game.average,Game.total,Game.evaluation_reflect,neg_div]
    rw [show -((sampleGame q g ω p).evaluation rule 1 1 n x/n)-h=
      -((sampleGame q g ω p).evaluation rule 1 1 n x/n-(-h)) by ring,abs_neg]
  exact ⟨-h,by simpa only [he] using ht,by simpa only [he] using ha⟩

end
end FiniteRange.Games
