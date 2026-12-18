import FiniteRange.Games.Assembly.SpatialCriterion
import FiniteRange.Games.Assembly.ExteriorPoint

/-! H9. The spatial estimate is needed at an age and site depending
on the field. Test it simultaneously at every possible scale. -/
open Filter Set MeasureTheory Real Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem spatial_slab {p : X →+ ℝ} {K : Set X} {r : TailKind}
    (h : m.Spatial p K r.horizons) {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ν : ℝ in 𝓝[>] (0:ℝ), ∀ᶠ z in r.horizons.good μ,
      ∀ R : ℝ, r.start ν z.1 ≤ R → ∀ x y : X, dist x 0 ≤ exp (3*r.length ν z.1)*R →
        dist y x ≤ R → y-x ∈ K → ∀ t : ℕ, α*R ≤ t → (t:ℝ) ≤ R →
          m.mean p t x z.2 ≤ m.mean p t y z.2 + ε + C*dist x y/t := by
  let A := max 5 (1/α)
  have hA : 5 ≤ A := le_max_left _ _
  have hA' : 1 < A := by linarith only [hA]
  obtain ⟨C,hC,hf⟩ := h A hA' ε he
  refine ⟨C,hC,?_⟩
  let F := m.spatialFailure p K C ε A
  let E := fun (n : ℕ) (B : ℝ) =>
    {ω | ∃ x : X, dist x 0 ≤ B ∧ ∀ a, dist x a ≤ n → ω ∈ F n a}
  have hh := m.slab_cover (r:=r) (F:=F) (E:=E)
    (fun _ _ _ _ hw => hw) (fun _ => measureReal_nonneg) hf
    (Eventually.of_forall fun n a => (m.spatial_law p K C ε A n a).le)
  filter_upwards [hh,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)] with ν hν hu
  have ht := (r.slab_bounds hu).and ((r.start_top hu).eventually (eventually_gt_atTop 0))
  have hg := r.horizons.of_eventually μ (P:=fun N _ => 0 < r.start ν N ∧
      ∀ k : ℕ, (r.slab ν N k:ℝ) ≤ 2^k*r.start ν N ∧ 2^k*r.start ν N ≤ 2*r.slab ν N k)
    (ht.mono fun _ hn _ => ⟨hn.2,fun k => ⟨(hn.1 k).2.1,(hn.1 k).2.2.1⟩⟩)
  filter_upwards [hν,hg] with z hz hn R hR x y hx hy hxy t ht₁ ht₂
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hn.1).mpr hR) (one_lt_two : (1:ℝ)<2)
  rw [pow_succ] at hk'
  let n := r.slab ν z.1 k
  have h₁ : (n:ℝ) ≤ R := (hn.2 k).1.trans ((le_div_iff₀ hn.1).mp hk)
  have h₂ : R ≤ 4*n := by
    unfold n
    linarith only [(div_lt_iff₀ hn.1).mp hk',(hn.2 k).2]
  have hnear : dist x 0 ≤ 4*exp (3*r.length ν z.1)*n := hx.trans
    (by linarith only [mul_le_mul_of_nonneg_left h₂ (exp_pos (3*r.length ν z.1)).le])
  have hgood : ∃ a : X, dist x a ≤ n ∧ z.2 ∉ F n a := by
    by_contra! hbad
    exact hz k ⟨x,hnear,hbad⟩
  obtain ⟨a,hxa,ha'⟩ := hgood
  have hlarge := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α:=ℝ) n)
  have hsize : R+n ≤ A*n := by linarith only [h₂,hlarge]
  have htime : (n:ℝ)/A ≤ t := by
    have hAα := (div_le_iff₀ ha).mp (show 1/α ≤ A from le_max_right _ _)
    apply (div_le_iff₀ (zero_lt_one.trans hA')).mpr
    linarith only [mul_le_mul_of_nonneg_right hAα (hn.1.le.trans hR),
      mul_le_mul_of_nonneg_right ht₁ (zero_lt_one.trans hA').le,h₁]
  exact m.spatial_comparison ha' (hxa.trans (by linarith only [hsize,hn.1,hR]))
    ((dist_triangle y x a).trans ((add_le_add hy hxa).trans hsize)) hxy htime
    (ht₂.trans (by linarith only [hsize,Nat.cast_nonneg (α:=ℝ) n]))

end
end FiniteRange.Games.TranslateModel
