import FiniteRange.Games.Assembly.OrderedTransfer

/-! The single-site thresholds agree with the ball thresholds for
ordered games. The comparison is only required at the tested slope. -/
open Filter MeasureTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def point (p : X →+ ℝ) (z : ℕ × Ω) := m.mean p z.1 0 z.2

def siteUpper (pos : X →+ E) (r : TailKind) (p : E) :=
  upper (r.horizons.good μ) (m.point (projectedPotential pos p))

def siteLower (pos : X →+ E) (r : TailKind) (p : E) :=
  lower (r.horizons.good μ) (m.point (projectedPotential pos p))

theorem point_tail (p : X →+ ℝ) {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : Rate (atTop : Filter ℕ)) : TailBound (r.good μ) (m.point p) := by
  have hb : ∀ᶠ z in r.good μ, |m.point p z-m.pureSymbol p| ≤ M := by
    filter_upwards [rate_pos r μ,rate_ae r h] with z hn hω
    exact m.symbol_bound p hω hn 0
  exact ⟨⟨m.pureSymbol p-M,hb.mono fun _ hz => by linarith only [(abs_le.mp hz).1]⟩,
    ⟨m.pureSymbol p+M,hb.mono fun _ hz => by linarith only [(abs_le.mp hz).2]⟩⟩

theorem site_order (pos : X →+ E) {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) (p : E) : m.pureSymbol (projectedPotential pos p)-M ≤ m.siteLower pos r p ∧
    m.siteLower pos r p ≤ m.siteUpper pos r p ∧ m.siteUpper pos r p ≤ m.level pos r p ∧
    m.level pos r p ≤ m.pureSymbol (projectedPotential pos p)+M := by
  let P := projectedPotential pos p
  have h₁ := m.point_tail P h r.horizons
  have h₂ := m.peak_tail P zero_le_one h r.horizons
  refine ⟨h₁.le_lower ?_,lower_le_upper h₁ h₁ (Eventually.of_forall fun _ => le_rfl),?_,
    h₂.upper_le ?_⟩
  · filter_upwards [rate_pos r.horizons μ,rate_ae r.horizons h] with z hn hω
    change m.pureSymbol P-M ≤ m.mean P z.1 0 z.2
    linarith only [(abs_le.mp (m.symbol_bound P hω hn 0)).1]
  · rw [← add_zero (m.level pos r p)]
    apply upper_transfer h₁ h₂
    apply Eventually.of_forall
    intro z
    obtain ⟨_,_,_,hh⟩ := m.peak_spec P zero_le_one z
    rw [add_zero]
    exact hh 0 (by simp)
  · filter_upwards [m.peak_symbol P zero_le_one h r.horizons] with z hz
    linarith only [(abs_le.mp hz).2]

theorem site_eq_level (pos : X →+ E) {M : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) (p : E)
    (hu : ∀ a k : ℝ, a < k → (∀ᶠ z in r.horizons.good μ, m.point (projectedPotential pos p) z ≤ a) →
      ∀ᶠ z in r.horizons.good μ, m.peak (projectedPotential pos p) 1 z ≤ k) :
    m.siteUpper pos r p = m.level pos r p := by
  apply le_antisymm (m.site_order pos h r p).2.2.1
  by_contra! hlt
  obtain ⟨k,hk,hk'⟩ := exists_between hlt
  apply hk'.not_ge
  obtain ⟨a,ha,ha'⟩ := exists_between hk
  exact (m.peak_tail _ zero_le_one h r.horizons).upper_le
    (hu a k ha' ((m.point_tail _ h r.horizons).upper_eventually ha))

theorem ordered_level [FiniteDimensional ℝ E] [Fintype ι]
    (pos : X →+ E) (b : Module.Basis ι ℝ E)
    (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) (p : E)
    (hc : m.OrderedClose pos b (projectedPotential pos p) r.horizons) :
    m.siteUpper pos r p = m.level pos r p :=
  m.site_eq_level pos h r p (fun _ _ => m.ordered_upper pos b hdist hcover hc)

end
end FiniteRange.Games.TranslateModel
