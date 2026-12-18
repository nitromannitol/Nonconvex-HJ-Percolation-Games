import FiniteRange.Games.Assembly.BoundaryTrial
import FiniteRange.Games.Assembly.BoundaryConclusion
import FiniteRange.Games.Assembly.BoundaryVertex

/-! H9. Data at the scale where the hull comparison is valid.
The escape cap uses the exterior at floor(s). The second support
comparison uses the window of all larger distances from the vertex. -/
open Filter Set MeasureTheory Real Metric
open scoped RealInnerProductSpace
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

structure Witness (p : E) (U V : E → ℝ) (K : Set E) (radial : Prop)
    (A δ H c u ξ τ M : ℝ) where
  ω : Ω
  z : X
  W : X → ℝ
  vertex : E
  s : ℝ
  a : ℝ
  cutoff : ℝ
  T : ℝ
  factor : ℝ
  size : 2 ≤ s
  inner : 0 < a
  shift : A*‖pos z-vertex‖ ≤ δ*s/4
  near : ∀ x, ‖pos x-vertex‖ < a*s → ‖pos x-pos z‖ ≤ s ∧ W x < δ*s/4
  cut : s ≤ cutoff
  cutW : A*(s+‖pos z-vertex‖)+δ*s/2 ≤ cutoff
  contact : BoundaryContact (m.game ω) m.rule pos p z W c cutoff
  hull : ∀ x, s/H ≤ dist x z → dist x z ≤ H*s →
    ∀ q ∈ K, ⟪q,pos x-pos z⟫+2*δ*dist x z ≤ W x
  cap : radial → ∀ q ∈ K, ‖q‖ ≤ A-1
  positive : 0 ≤ factor
  at_floor : T ≤ (⌊s⌋₊:ℝ) ∧ dist z 0 ≤ factor*(⌊s⌋₊:ℝ)
  step : 2 ≤ τ*(a*s)
  height : T ≤ τ*(a*s)/2
  fit : ∀ l, a*s ≤ l → ‖vertex-pos 0‖+l ≤ factor*(τ*l/2)
  exterior : BoundaryExteriorGood (m.game ω) m.rule pos U V p 0 A ξ T factor
  low : m.LateLow pos p u ω
  pay : ∀ x i j, |m.g ω x i j| ≤ M

variable {m pos} {p : E} {U V : E → ℝ} {K : Set E} {radial : Prop}
  {A δ H c u ξ τ M : ℝ}

theorem Witness.cap_low (w : m.Witness pos p U V K radial A δ H c u ξ τ M)
    (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hH : 0 < H) (hD : m.D ≤ H)
    (hb : ∀ q ∈ K, ‖q‖ ≤ A) {c' : ℝ} (hgap : c'+ξ < c-2*A/H)
    (Low : Set E) (hcap : ¬radial → ∀ q ∈ Low, c' ≤ U q → ‖q-p‖ ≤ A-1) :
    ∀ q ∈ K, p+q ∈ Low → ‖q‖ ≤ A-1 := by
  by_cases hr : radial
  · exact fun q hq _ => w.cap hr q hq
  exact boundary_escape_cap (m.game w.ω) m.rule pos hdist p 0 w.z w.W U V Low
    hA m.one_le hδ w.size hH hD m.jump hb w.cut w.contact w.hull hgap
    w.at_floor.1 w.at_floor.2 w.exterior (hcap hr)

theorem Witness.impossible (w : m.Witness pos p U V K radial A δ H c u ξ τ M)
    (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hK : IsCompact K)
    (hA : 0 < A) (hM : 0 ≤ M) (hδ : 0 < δ) (hH : 2 ≤ H) (hD : m.D ≤ H)
    (hbody : closedBall (0:E) δ ⊆ K) (hb : ∀ q ∈ K, ‖q‖ ≤ A)
    {k₁ k₂ ε η : ℝ} (hτ : 0 < τ) (he : 0 ≤ ε) (hgap : k₁+ε*m.D ≤ k₂)
    (hstep : m.D*τ ≤ η) (hshort : (M+m.D*‖p‖+|k₁|)*τ ≤ δ)
    (hu : u < k₁) (hc : k₁ ≤ c)
    (herror : ∀ z q : E, q∈K → supportValue K z=⟪q,z⟫ →
      ∀ v : E, ‖v‖≤η*‖z‖ →
        supportValue K (z+v)≤supportValue K z+⟪q,v⟫+ε*‖v‖)
    (hfront : ∀ q ∈ frontier K, k₂+ξ ≤ V (p+q)) : False := by
  have hs := w.size
  have hfit : w.s+m.D ≤ H*w.s := by
    linarith only [hD,hH,hs,mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hs)]
  exact boundary_support_contradiction (m.game w.ω) m.rule pos hdist p w.vertex 0 w.z w.W
    U V hK m.pos hA (add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg _))) hδ
    (by linarith only [hs]) hH hfit w.inner hτ he hgap hstep hshort hu hc hbody hb
    m.jump (m.projected_payoff pos hdist p w.pay) w.shift w.near w.cut
    (by linarith only [hs,w.cut]) w.cutW w.contact w.hull herror w.step w.height
    w.positive w.fit hfront w.exterior w.low

end
end FiniteRange.Games.TranslateModel
