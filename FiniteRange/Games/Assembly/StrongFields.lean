import FiniteRange.Games.Assembly.StrongBall
import FiniteRange.Games.Assembly.TailEvent

/-! H11. A strong exceptional bound survives every shift in a
proportional ball. A half-unit net is exact on a separated lattice. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d)

omit [IsProbabilityMeasure μ] in
include m in
theorem countable_sites : Countable X := by
  have hh := Set.countable_iUnion (fun n : ℕ => (m.finite 0 n).countable)
  apply Set.countable_univ_iff.mp
  apply hh.mono
  intro x _
  obtain ⟨n,hn⟩ := exists_nat_gt (dist x 0)
  exact mem_iUnion.mpr ⟨n,hn.le⟩

theorem strong_fields (hsep : ∀ x y : X, dist x y < 1 → x = y)
    {i : ℕ} (P : ℕ → PayoffField X I J → Prop) (hm : ∀ n, MeasurableSet {f | P n f})
    (h : ∀ᶠ z in (TailKind.strong i).horizons.good μ, P z.1 (m.g z.2)) :
    ∀ᶠ z in (TailKind.strong i).horizons.good μ, ∀ x, dist x 0 ≤ z.1 →
      P z.1 (fun y => m.g z.2 (y+x)) := by
  let r := (TailKind.strong i).horizons
  rw [r.eventually_pair μ] at h ⊢
  have hc := zero_lt_one.trans_le (netConstant_one d)
  apply r.mono _ (strong_polynomial (i:=i) h
    (fun _ => measureReal_nonneg) (show 0 < netConstant d * 2^d by positivity) d)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨F,hF,hnet⟩ := double_net m.embed m.iso 0
    (by norm_num : (0:ℝ) < 1/2) (show 1 ≤ 2*(n:ℝ) by linarith)
    (show (n:ℝ) = 2*n*(1/2) by ring)
  rw [mul_pow,← mul_assoc] at hF
  let E := fun x => {ω | ¬P n (fun y => m.g ω (y+x))}
  have hlaw (x : X) : μ.real (E x) ≤ μ.real {ω | ¬P n (m.g ω)} := by
    have hh := m.law (fun f z => ¬P n (fun y => f (y+z))) (by
      simp only [add_zero]
      exact (hm n).compl) (by intro f z; simp only [add_zero]) x
    simp only [add_zero] at hh
    exact hh.le
  refine (cover_probability (E:=E) F ?_ (fun x _ => hlaw x)).trans
    (mul_le_mul_of_nonneg_right hF measureReal_nonneg)
  intro ω hw
  by_contra hh
  apply hw
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hnet x (by linarith only [hn',hx])
  rw [← hsep x y (by linarith only [hxy])] at hy
  exact of_not_not (fun hbad => hh ⟨x,hy,hbad⟩)

end
end FiniteRange.Games.TranslateModel
