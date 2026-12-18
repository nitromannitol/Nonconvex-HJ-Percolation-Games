import FiniteRange.Games.Assembly.PointLevels

/-! For the strong classes the singleton tail already controls the
whole ball. A half-unit net is exact on an integer lattice. -/
open Filter MeasureTheory Real Set
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

theorem strong_polynomial {i : ℕ} {f : ℕ → ℝ}
    (hf : (TailKind.strong i).small atTop Nat.cast f) (hn : ∀ n, 0 ≤ f n)
    {C : ℝ} (hC : 0 < C) (d : ℕ) :
    (TailKind.strong i).small atTop Nat.cast (fun n => C*(n:ℝ)^d*f n) := by
  rw [TailKind.strong_iff] at hf ⊢
  apply hf.absorb (C := (d:ℝ)+1) (by positivity)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    ((logPower_tendsto (Nat.succ_ne_zero i)).comp ht).eventually
      (eventually_ge_atTop (log C))] with n hn' hl hc
  apply mul_le_mul_of_nonneg_right _ (hn _)
  change 0 < (n:ℝ) at hn'
  change 1 ≤ log (n:ℝ) at hl
  change log C ≤ log (n:ℝ)^(i+1) at hc
  rw [← log_le_iff_le_exp (by positivity : 0 < C*(n:ℝ)^d),
    log_mul hC.ne' (pow_pos hn' d).ne',log_pow]
  rw [add_mul,one_mul,add_comm (log C)]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_self_pow₀ hl (Nat.succ_ne_zero i)) (Nat.cast_nonneg d)) hc

namespace TranslateModel
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem strong_hit (hsep : ∀ x y : X, dist x y < 1 → x = y)
    (p : X →+ ℝ) {i : ℕ} {B : Set ℝ} (hb : MeasurableSet B)
    (h : (TailKind.strong i).small atTop Nat.cast
      (fun n : ℕ => μ.real {ω | m.mean p n 0 ω ∈ B})) :
    (TailKind.strong i).small atTop Nat.cast
      (fun n : ℕ => μ.real (m.hit p n n B 0)) := by
  have hc := zero_lt_one.trans_le (netConstant_one d)
  apply (TailKind.strong i).horizons.mono _ (strong_polynomial h
    (fun _ => measureReal_nonneg) (show 0 < netConstant d * 2^d by positivity) d)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨F,hF,hnet⟩ := double_net m.embed m.iso 0
    (by norm_num : (0:ℝ) < 1/2) (show 1 ≤ 2*(n:ℝ) by linarith)
    (show (n:ℝ) = 2*n*(1/2) by ring)
  rw [mul_pow,← mul_assoc] at hF
  have he (a : X) : m.hit p n 0 B a = {ω | m.mean p n a ω ∈ B} := by
    ext ω
    simp [hit,dist_le_zero]
  rw [← he 0]
  refine (cover_probability (E := m.hit p n 0 B) F ?_
    (fun a _ => (m.hit_law p n 0 hb a).le)).trans
    (mul_le_mul_of_nonneg_right hF measureReal_nonneg)
  rintro ω ⟨x,hx,hb⟩
  obtain ⟨y,hy,hxy⟩ := hnet x (by linarith only [hn',hx])
  rw [← hsep x y (by linarith only [hxy])] at hy
  exact ⟨x,hy,x,(dist_self x).le,hb⟩

theorem strong_level (hsep : ∀ x y : X, dist x y < 1 → x = y)
    (pos : X →+ E) {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (i : ℕ) (p : E) :
    m.siteUpper pos (.strong i) p = m.level pos (.strong i) p := by
  apply m.site_eq_level pos h
  intro a k hak ha
  have hs := ((TailKind.strong i).horizons.upper_iff μ).mp ha
  apply ((TailKind.strong i).horizons.upper_iff μ).mpr
  simp_rw [m.peak_failure _ _ zero_le_one,one_mul]
  apply m.strong_hit hsep _ measurableSet_Ioi
  apply (TailKind.strong i).horizons.mono _ hs
  exact Eventually.of_forall fun _ => measureReal_mono (fun _ hh => hak.trans hh)

end TranslateModel
end
end FiniteRange.Games
