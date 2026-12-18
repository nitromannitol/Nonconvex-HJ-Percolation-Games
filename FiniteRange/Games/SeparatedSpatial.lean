import FiniteRange.Games.PairSpatialTail
import FiniteRange.Games.Criteria

/-! G1(ii) and S4: the actual separate-sign directional comparisons on
bounded slope sets and proportional spatial boxes. -/

open MeasureTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

theorem separated_directional_spatial (u v : Site d)
    (hmove : ∀ i j, separatedMoves u v i j ≠ 0)
    (g : Ω → PayoffField (Site d) Bool Bool) {M : ℝ} (hs : StandingHypotheses μ g M)
    (rule : Rule) {S L : ℝ} (hS : 0≤S) (hL : 0≤L)
    (hm : ∀ i j, ‖embed (separatedMoves u v i j)‖≤L)
    (i j : Bool) (η b : ℝ) (hη : 0<η) (hb : 0<b) (D : ℕ) :
    ∃ B C c : ℝ, 0≤B∧0<C∧0<c∧∀ N : ℕ, 0<N → ∃ E : Set Ω,
      μ.real E≤C*Real.exp (-c*N)∧∀ ω∉E, ∀ p : Space d, ‖p‖≤S →
      ∀ n m : ℕ, ∀ x : Site d,
        dist (embed x) 0≤D*N → dist (embed (x+m • separatedMoves u v i j)) 0≤D*N →
        (sampleGame (separatedMoves u v) g ω p).total rule n x-
          (sampleGame (separatedMoves u v) g ω p).total rule n (x+m • separatedMoves u v i j)≤
          η*n+B*m+b*N := by
  let f := fun pay : SiteVector Bool Bool => pay (!i) j
  have hf : Measurable f := (measurable_pi_apply j).comp (measurable_pi_apply (!i))
  have hp : ∀ᵐ ω ∂μ, (latticeGame (separatedMoves u v) (g ω)).PairBounds rule
    (separatedMoves u v i j) (separatedMoves u v (!i) j) (fun x => f (g ω x)) M := by
    filter_upwards [hs.bounded] with ω hω
    intro x F
    exact separated_pair_bounds u v (g ω) rule hω i j F x
  have hBq (k l : Bool) : M+S*‖embed (separatedMoves u v k l)‖≤M+S*L :=
    add_le_add_right (mul_le_mul_of_nonneg_left (hm k l) hS) M
  obtain ⟨P,C,c,hP,hC,hc,h⟩ := pair_spatial_tail (separatedMoves u v) g hs.measurable hs.stationary hs.finiteRange f hf rule
    (separatedMoves u v i j) (separatedMoves u v (!i) j) (hmove (!i) j) hs.bound_nonneg hs.bounded
    (hs.bounded.mono fun ω hω x => hω x (!i) j) hp D hS (hBq i j) hBq
    (η := η/2) (b := b/2) (by positivity) (by positivity)
  refine ⟨2*P+2*(M+S*L),C,c,by linarith [mul_nonneg hS hL,hs.bound_nonneg],hC,hc,?_⟩
  intro N hN
  obtain ⟨E,hE,hcomp⟩ := h N hN
  refine ⟨E,hE,?_⟩
  intro ω hω p hp' n m x hx hy
  have hh := hcomp ω hω p hp' n m x hx hy
  exact hh.trans_eq (by ring)

end
end FiniteRange.Games
