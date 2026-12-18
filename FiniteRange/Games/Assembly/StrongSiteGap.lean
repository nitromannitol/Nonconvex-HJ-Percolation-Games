import FiniteRange.Games.Assembly.StrongBall
import FiniteRange.Games.Assembly.LevelPair
import FiniteRange.Games.Assembly.ExponentialRate
import FiniteRange.Games.Assembly.TailEvent

/-! S5 to H1. Large tilts with bounded symbol have a narrow threshold
interval as soon as a single site has fixed-precision concentration. -/
open Filter MeasureTheory Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (pos : X →+ E)

theorem strong_floor (hsep : ∀ x y : X, dist x y < 1 → x = y)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (i : ℕ) (p : E) :
    m.siteLower pos (.strong i) p = m.floorLevel pos (.strong i) p := by
  unfold floorLevel reflect
  rw [← m.reverse.strong_level hsep pos (m.reverse_pay h),m.reverse_upper pos h,neg_neg,neg_neg]

theorem strong_site_bounds (hsep : ∀ x y : X, dist x y < 1 → x = y)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (i : ℕ) (p : E) {ε a C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (ht : ∀ n : ℕ, 0 < n → μ.real {ω | ε < |m.mean (projectedPotential pos p) n 0 ω-a|} ≤
      C*exp (-c*n)) :
    m.level pos (.strong i) p ≤ a+ε ∧ a-ε ≤ m.floorLevel pos (.strong i) p := by
  let r := (TailKind.strong i).horizons
  let P := projectedPotential pos p
  have hh : ∀ᶠ z in r.good μ, |m.point P z-a| ≤ ε := by
    rw [r.eventually_pair μ]
    apply exponential_strong i hC hc
    filter_upwards [eventually_gt_atTop 0] with n hn
    simpa only [point,P,not_le] using ht n hn
  have hb := m.point_tail P h r
  have hu : m.siteUpper pos (.strong i) p ≤ a+ε :=
    hb.upper_le (hh.mono fun z hz => by linarith only [(abs_le.mp hz).2])
  have hl : a-ε ≤ m.siteLower pos (.strong i) p :=
    hb.le_lower (hh.mono fun z hz => by linarith only [(abs_le.mp hz).1])
  rw [← m.strong_level hsep pos h,← m.strong_floor pos hsep h]
  exact ⟨hu,hl⟩

theorem strong_site_gap (hsep : ∀ x y : X, dist x y < 1 → x = y)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (i : ℕ) (p : E) {ε a C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (ht : ∀ n : ℕ, 0 < n → μ.real {ω | ε < |m.mean (projectedPotential pos p) n 0 ω-a|} ≤
      C*exp (-c*n)) :
    m.level pos (.strong i) p - m.floorLevel pos (.strong i) p ≤ 2*ε := by
  obtain ⟨hu,hl⟩ := m.strong_site_bounds pos hsep h i p hC hc ht
  linarith only [hu,hl]

end
end FiniteRange.Games.TranslateModel
