import FiniteRange.Games.Assembly.TranslateEvents
import FiniteRange.Games.Assembly.Net
import FiniteRange.Shared.Split

/-! H5 on one translate. Only geometrically separated pairs of fixed
centers enter the independence estimate. -/
open MeasureTheory ProbabilityTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem contact_split_bound (p q : X →+ ℝ) {u v V r R N : ℝ} (c : ℝ)
    (hu : 0 ≤ u) (huv : u ≤ v) (hV : V ≤ v)
    (hlin : ∀ x y, q x-p x-(q y-p y) ≤ u*dist x y)
    (hr : 0 < r) (hrange : m.ρ < 3*r) (hN : 9 ≤ N) (hR : R = N*r)
    (hsmall : r+u*R < R) (hgap : 10*v*r < (v-V)*(R-r))
    (k : ℕ) (hk : 0 < k) (hkr : m.D*k = r) :
    μ.real (m.contact p q V c R 0) ≤
      (netConstant d * N^d)^2 * (μ.real (m.contact p q v c r 0)^2 +
        μ.real (m.hit q k r (Set.Ici c) 0)) := by
  classical
  have hsize : 9*r ≤ R := hR ▸ mul_le_mul_of_nonneg_right hN hr.le
  have hv := hu.trans huv
  have hlin' (x y : X) : q x-p x-(q y-p y) ≤ v*dist x y :=
    (hlin x y).trans (mul_le_mul_of_nonneg_right huv dist_nonneg)
  obtain ⟨F,hcard,hcover⟩ := double_net m.embed m.iso (0 : X) hr (by linarith : 1 ≤ N) hR
  refine le_trans (split_probability (C := m.contact p q v c r)
    (W := m.hit q k r (Set.Ici c)) F (fun a b => 7*r < dist a b)
    (fun a _ => (m.contact_law p q hv hlin' c hr.le a).le)
    (fun a _ => (m.hit_law q k r measurableSet_Ici a).le) ?_ ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2)
      (add_nonneg (sq_nonneg _) measureReal_nonneg))
  · intro a _ b _ hab
    refine (m.indep {x | dist x a ≤ 2*r} {y | dist y b ≤ 2*r}
      ⟨3*r,hrange,fun _ hx _ hy => (separated_supports hx hy hab).le⟩).indepSet_of_measurableSet
      (m.contact_local m.g p q hv hlin' c hr.le a)
      (m.contact_local m.g p q hv hlin' c hr.le b)
  rintro ω ⟨y,hy,W,hW⟩
  rcases (m.game ω).contact_split m.rule m.jump p q hr (by linarith : r < R) hV hv
    hu hsmall hgap hlin k hk hkr y W hW (m.finite y R).toFinset
    (fun x => (m.finite y R).mem_toFinset) with ⟨z,hz,h⟩ | ⟨z,hfar,hz,h⟩
  · obtain ⟨a,ha,hza⟩ := hcover z (by linarith [dist_triangle z y 0])
    refine Or.inl ⟨a,ha,z,hza,?_⟩
    exact (le_div_iff₀ (by positivity : 0 < (k:ℝ))).mpr h
  · obtain ⟨a,ha,hya⟩ := hcover y (by linarith)
    obtain ⟨b,hb,hzb⟩ := hcover z (by linarith [dist_triangle z y 0])
    refine Or.inr ⟨a,ha,b,hb,separated_centers hya hzb (by rwa [dist_comm]),
      ⟨y,hya,W,?_⟩,⟨z,hzb,_,h⟩⟩
    exact (m.game ω).contact_restrict m.rule m.D p q hV (by linarith) y W hW

end
end FiniteRange.Games.TranslateModel
