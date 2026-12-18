import FiniteRange.Games.Assembly.RadialShift

/-! H11. Strong site-triggered contacts also work at a maximum
anywhere on the unit ball, with twice the allowed center radius. -/
open Filter MeasureTheory Set Topology Real
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem strong_radial (pos : X →+ E) (hsep : ∀ x y : X, dist x y < 1 → x = y)
    (i : ℕ) (h : m.Radial pos (.strong i) false) : m.Radial pos (.strong i) true := by
  let r := TailKind.strong i
  intro p c a hca
  obtain ⟨B,α,hB,hα,hr⟩ := h p c a hca
  refine ⟨B,α,hB,hα,?_⟩
  filter_upwards [hr,self_mem_nhdsWithin] with ν hν hν'
  let P := projectedPotential pos p
  let A := fun n : ℕ => (n:ℝ)*exp (r.length ν n/2)
  let F := fun n => m.radialTest P n a c (A n) (α*n) B (r.start ν n)
  have hs : ∀ᶠ z in r.horizons.good μ, F z.1 (m.g z.2) := by
    simp only [trigger,Bool.false_eq_true,if_false,one_mul] at hν
    exact hν
  have hh := m.strong_fields hsep (i:=i) F (fun n =>
    m.radialTest_measurable _ _ _ _ _ _ _ _ hB.le) hs
  have ha : ∀ᶠ z in r.horizons.good μ, (z.1:ℝ) ≤ A z.1 := by
    apply r.horizons.of_eventually μ (P:=fun n _ => (n:ℝ) ≤ A n)
    filter_upwards [(r.length_top (show 0 < ν from hν')).eventually
      (eventually_ge_atTop 0)] with n hn _
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_exp_iff.mpr (div_nonneg hn (by norm_num)))
  filter_upwards [hh,ha] with z hz hza hhigh
  obtain ⟨x,hx,he,_⟩ := m.peak_spec P zero_le_one z
  rw [one_mul] at hx
  have hval : a < m.mean P z.1 x z.2 := he ▸ (show a < m.peak P 1 z from hhigh)
  obtain ⟨y,W,hy,hw⟩ := hz x hx (by rw [m.mean_shift,zero_add]; exact hval)
  refine ⟨y+x,fun t => W (t+ -x),?_,?_⟩
  · have hd := m.shift y 0 x
    rw [zero_add] at hd
    change dist (y+x) 0 ≤ 2*A z.1
    linarith only [hd,dist_triangle (y+x) x 0,hy,hx,hza]
  · have ht := m.radial_shift (fun t => m.g z.2 (t+x)) (-x) (y+x) P W
      (c:=c) (R:=α*z.1) (C:=B) (e:=r.start ν z.1) (by simpa only [add_neg_cancel_right] using hw)
    simpa only [add_neg_cancel_right,neg_add_cancel_right] using ht

end
end FiniteRange.Games.TranslateModel
