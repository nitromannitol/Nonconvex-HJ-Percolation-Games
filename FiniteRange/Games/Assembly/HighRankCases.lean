import FiniteRange.Games.Assembly.CriterionInduction
import FiniteRange.Games.Assembly.SpatialReverse
import FiniteRange.Games.Assembly.StrongBall

/-! H1 and H11. Spatial increments in a single comparison order
suffice in both games. Under the strong radial hypothesis the spatial
error need only vanish. The ball-trigger variant needs only low balls
on dense sets and no ordered spatial comparison. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] (pos : X →+ E) (b : Module.Basis ι ℝ E)

def AllSpatial (R : Rate (atTop : Filter ℕ)) :=
  ∀ p, m.Spatial (projectedPotential pos p) (positiveSteps pos b) R

def SiteOrder (r : TailKind) :=
  m.AllSpatial pos b r.horizons ∨
    ((∃ i, r = .strong i) ∧ m.AllSpatial pos b (vanishing atTop))

def HighRankCase (r : TailKind) : Prop :=
  (m.GapBound pos r ∧ m.AllSpatial pos b r.horizons) ∨
  ((∃ e, m.symbolAt pos e ≠ 0) ∧
    ((m.SiteOrder pos b r ∧ m.Radial pos r false ∧ m.reverse.Radial pos r false) ∨
      (Dense {q | m.LowBall (projectedPotential pos q)} ∧
        Dense {q | m.reverse.LowBall (projectedPotential pos q)} ∧
        m.Radial pos r true ∧ m.reverse.Radial pos r true)))

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem all_reverse {R : Rate (atTop : Filter ℕ)} (h : m.AllSpatial pos b R) :
    m.reverse.AllSpatial pos (b.map (LinearEquiv.neg ℝ)) R :=
  fun p => m.spatial_reverse pos b p (h (-p))

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem site_reverse {r : TailKind} (h : m.SiteOrder pos b r) :
    m.reverse.SiteOrder pos (b.map (LinearEquiv.neg ℝ)) r := by
  rcases h with h|⟨hr,h⟩
  · exact Or.inl (m.all_reverse pos b h)
  exact Or.inr ⟨hr,m.all_reverse pos b h⟩

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ E] [Fintype ι] in
theorem site_vanish {r : TailKind} (h : m.SiteOrder pos b r) :
    m.AllSpatial pos b (vanishing atTop) := by
  rcases h with h|⟨_,h⟩
  · exact fun p => m.spatial_vanish (r:=r) (h p)
  exact h

theorem site_levels (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
    (hsep : ∀ x y : X, dist x y < 1 → x = y)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (ho : m.SiteOrder pos b r) :
    ∀ p, m.siteUpper pos r p = m.level pos r p := by
  rcases ho with ho|⟨⟨i,rfl⟩,_⟩
  · exact fun p => m.ordered_level pos b hdist hcover h r p (m.spatial_close pos b (ho p))
  exact m.strong_level hsep pos h i

theorem criterion_of_case (hdist : ∀ x y, dist x y = ‖pos x-pos y‖) (hcover : CoversSpace pos)
    (hsep : ∀ x y : X, dist x y < 1 → x = y)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hc : m.HighRankCase pos b r) : m.Criterion pos b r := by
  let b' := b.map (LinearEquiv.neg ℝ)
  rcases hc with ⟨hg,hsp⟩|⟨hs,hsite|hball⟩
  · have hd := m.site_vanish pos b (r:=r) (Or.inl hsp)
    have hg' : m.reverse.GapBound pos r := by
      intro A ε he
      obtain ⟨R,hR⟩ := hg A ε he
      refine ⟨R,fun q hq hgap => ?_⟩
      have hu := congrFun (m.reverse_level pos r) q
      have hv := congrFun (m.reverse_floor pos r) q
      simp only [reflect] at hu hv
      rw [← norm_neg]
      apply hR
      · have hh := m.reverse_symbol pos (-q)
        rw [neg_neg] at hh
        rwa [hh,abs_neg] at hq
      · linarith only [hu,hv,hgap]
    exact ⟨Or.inr hg,m.spatial_dense pos b hdist hcover hd,
      m.reverse.spatial_dense pos b' hdist hcover (m.all_reverse pos b hd),
      Or.inr ⟨hg,hsp⟩,Or.inr ⟨hg',m.all_reverse pos b hsp⟩⟩
  · obtain ⟨ho,hr,hr'⟩ := hsite
    have hd := m.site_vanish pos b ho
    exact ⟨Or.inl hs,m.spatial_dense pos b hdist hcover hd,
      m.reverse.spatial_dense pos b' hdist hcover (m.all_reverse pos b hd),
      Or.inl ⟨false,hr,fun _ => m.site_levels pos b hdist hcover hsep h ho⟩,
      Or.inl ⟨false,hr',fun _ => m.reverse.site_levels pos b' hdist hcover hsep
        (m.reverse_pay h) (m.site_reverse pos b ho)⟩⟩
  · obtain ⟨hd,hd',hr,hr'⟩ := hball
    exact ⟨Or.inl hs,hd,hd',Or.inl ⟨true,hr,by simp⟩,Or.inl ⟨true,hr',by simp⟩⟩

end
end FiniteRange.Games.TranslateModel
