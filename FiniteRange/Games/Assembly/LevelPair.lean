import FiniteRange.Games.Assembly.Reflection
import FiniteRange.Shared.Boundary

/-! H1–H3 and H11. Both levels on balls, including their order,
symbol bounds, and the compatibility of the two active limits. -/
open Filter MeasureTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

def floorLevel (r : TailKind) := reflect (m.reverse.level pos r)

def symbolAt (p : E) := m.pureSymbol (projectedPotential pos p)

omit [IsProbabilityMeasure μ] in
theorem reverse_symbol (p : E) : m.reverse.symbolAt pos (-p) = -m.symbolAt pos p := by
  unfold symbolAt pureSymbol
  rw [← matrixValue_reflect]
  change matrixValue m.rule.reflect (fun j i => -projectedPotential pos (-p) (m.moves i j)) = _
  simp only [projectedPotential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,inner_neg_left,neg_neg]

theorem order (r : TailKind) (p : E) {M : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) :
    m.symbolAt pos p-M ≤ m.floorLevel pos r p ∧
    m.floorLevel pos r p ≤ m.siteLower pos r p ∧
    m.siteLower pos r p ≤ m.siteUpper pos r p ∧
    m.siteUpper pos r p ≤ m.level pos r p ∧
    m.level pos r p ≤ m.symbolAt pos p+M := by
  obtain ⟨_,_,h₁,h₂⟩ := m.reverse.site_order pos (m.reverse_pay h) r (-p)
  rw [m.reverse_upper pos h,neg_neg] at h₁
  change m.reverse.level pos r (-p) ≤ m.reverse.symbolAt pos (-p) + M at h₂
  rw [m.reverse_symbol] at h₂
  unfold floorLevel reflect
  exact ⟨by linarith only [h₂],by linarith only [h₁],(m.site_order pos h r p).2⟩

theorem floor_continuous (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) (r : TailKind) :
    Continuous (m.floorLevel pos r) :=
  ((m.reverse.level_continuous pos hdist (m.reverse_pay h) r).comp continuous_neg).neg

variable [FiniteDimensional ℝ E]
theorem active_floor (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    {r : TailKind} {p : E} (hp : Active (m.floorLevel pos r) p) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in (vanishing (atTop : Filter ℕ)).good μ, ∀ x, dist x 0 ≤ z.1 →
      |m.mean (projectedPotential pos p) z.1 x z.2 - m.floorLevel pos r p| < ε := by
  have ha : Active (m.reverse.level pos r) (-p) := by
    intro hh
    apply hp
    exact ((continuous_neg.tendsto p).eventually hh).mono fun _ hq => congrArg Neg.neg hq
  filter_upwards [m.reverse.active_ball pos hdist hM (m.reverse_pay hpay) hd ha he] with z hz x hx
  have h := hz x hx
  rw [m.reverse_mean,neg_neg] at h
  unfold floorLevel reflect
  rw [← abs_neg,neg_sub,sub_eq_add_neg,add_comm,← sub_eq_add_neg]
  exact h

theorem active_equal (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.LowBall (projectedPotential pos q)})
    (hd' : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    {r : TailKind} {p : E} (hv : Active (m.floorLevel pos r) p)
    (hu : Active (m.level pos r) p) : m.floorLevel pos r p = m.level pos r p := by
  by_contra hne
  have hε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨z,h₁,h₂⟩ := ((m.active_floor pos hdist hM hpay hd' hv hε).and
    (m.active_ball pos hdist hM hpay hd hu hε)).exists
  have hx : dist (0:X) 0 ≤ (z.1:ℝ) := by simp
  have h₃ := abs_sub_le (m.floorLevel pos r p) (m.mean (projectedPotential pos p) z.1 0 z.2)
    (m.level pos r p)
  rw [abs_sub_comm (m.floorLevel pos r p) (m.mean _ _ _ _)] at h₃
  linarith only [h₁ 0 hx,h₂ 0 hx,h₃]

end
end FiniteRange.Games.TranslateModel
