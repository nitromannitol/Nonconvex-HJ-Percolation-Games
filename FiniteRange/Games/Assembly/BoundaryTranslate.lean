import FiniteRange.Games.Assembly.BoundaryConclusion
import FiniteRange.Games.Assembly.ProjectedMean

/-! H9 tests on one actual translated move lattice. The finite ball and
the jump estimates come from TranslateModel, while all slope tests use
the specified inner-product span. -/
open Set MeasureTheory Filter FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X] [MeasurableSpace Ω]
  {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem boundary_exterior_good_iff (pos : X→+E) (U V : E→ℝ) (p : E) (x₀ : X)
    (ω : Ω) (A ξ T₀ Kext : ℝ) :
    BoundaryExteriorGood (m.game ω) m.rule pos U V p x₀ A ξ T₀ Kext ↔
    ∀ (q : E) (x : X) (t : ℕ), ‖q-p‖≤A → 0<t → T₀≤(t:ℝ) →
      dist x x₀≤Kext*t →
      V q-ξ≤m.mean (projectedPotential pos q) t x ω ∧
        m.mean (projectedPotential pos q) t x ω≤U q+ξ := Iff.rfl

theorem translated_boundary_hull (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    (ω : Ω) (p : E) (y z : X) (W : X→ℝ)
    {A b c δ H u w Cshift cutoff slack : ℝ}
    {n : ℕ} {q : ℕ→E} {Low : Set E}
    (hA : 2≤A) (hH : 2≤H) (hu : 1≤u) (hC : 0≤Cshift)
    (hbc : b<c) (hδ : 0<δ) (hδ' : δ≤1/8)
    (hgap : 4*δ≤(c-b)/(128*m.D)) (hslack : b+slack≤(b+c)/2)
    (hlist : SlopeList Low 0 δ A q n) (hq : ∀ i≤n, ‖q i‖≤A)
    (hcenter : dist z y≤Cshift*u)
    (hw₁ : (2*Cshift+64*m.D+2)*(2^(n+1)*H)≤w)
    (hw₂ : 2*(2^(n+1)*H)≤w) (hw₃ : 2*Cshift≤w^2)
    (hsize : 64*m.D≤(w*u)/(2^(n+1)*H))
    (hbudget : (A+1)*(2^(n+1)*H)*(w*u)≤cutoff)
    (hcontact : BoundaryContact (m.game ω) m.rule pos p z W c cutoff)
    (hring : ∀ x (t : ℕ), u≤dist x y → dist x y≤w^2*u → u≤(t:ℝ) →
      m.D*t≤dist x y/8 → ∀ i≤n,
        m.mean (projectedPotential pos (p+q i)) t x ω≤b+slack) :
    ∀ x, w*u/H≤dist x z → dist x z≤H*(w*u) →
      ∀ r∈slopeBody (slopeHull q n) δ A, ⟪r,pos x-pos z⟫+2*δ*dist x z≤W x := by
  classical
  let G := m.game ω
  let ball := fun (x : X) (t : ℕ) => (m.finite x (m.D*t)).toFinset
  have hball : ∀ x t v, v∈ball x t ↔ dist v x≤m.D*t := by
    intro x t v
    simp [ball]
  apply boundary_hull_margin G m.rule pos hdist p y z W m.one_le m.jump hA hH hu hC hbc hδ hδ'
    hgap hslack hlist hq hcenter hw₁ hw₂ hw₃ hsize hbudget hcontact ball hball
  intro x t h₁ h₂ h₃ h₄ i hi
  have hpos : 0<(t:ℝ) := by linarith only [hu,h₃]
  exact (div_le_iff₀ hpos).mp (hring x t h₁ h₂ h₃ h₄ i hi)

end
end FiniteRange.Games.TranslateModel
