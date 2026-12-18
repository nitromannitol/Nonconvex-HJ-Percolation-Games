import FiniteRange.Games.TreeVisits
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! S1/S2. The same actual observed-tree visit criterion controls
discounted values. The proof uses the bounded normalized fixed point
and the truncated hitting values, so it applies directly to any
construction of that unique fixed point. -/

open Filter Topology
open scoped Classical
namespace FiniteRange.Games
noncomputable section
namespace TurnTree

variable {A X : Type*} [AddCommGroup X]

theorem discount_hitting_comparison (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (V : X→ℝ) {M rate : ℝ} (hM : 0≤M) (hr : 0≤rate) (hr' : rate≤1)
    (hpay : ∀ x a, |g x a|≤M) (hV : ∀ x, |V x|≤M)
    (hfix : ∀ x, V x=tree.value (fun l => rate*g x l+(1-rate)*V (x+q l)))
    (x y : X) (n : ℕ) :
    V x-V y≤2*M*rate*tree.hittingValue q y n x+2*M*(1-rate)^n := by
  induction n generalizing x with
  | zero =>
    simp only [hittingValue,mul_zero,pow_zero,mul_one,zero_add]
    linarith only [(abs_le.mp (hV x)).2,(abs_le.mp (hV y)).1]
  | succ n ih =>
    by_cases hxy : x=y
    · subst x
      simp [hittingValue]
      exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hr') _)
    · have hnon : 0≤2*M*rate := by positivity
      have hpt (a : A) : rate*g x a+(1-rate)*V (x+q a)≤
          2*M*rate*tree.hittingValue q y n (x+q a)+(V y+2*M*rate+2*M*(1-rate)^(n+1)) := by
        have hh := ih (x+q a)
        have hhit := tree.hittingValue_nonneg q y (x+q a) n
        have hh' := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hr')
        have hp := mul_le_mul_of_nonneg_left (abs_le.mp (hpay x a)).2 hr
        have hv := mul_le_mul_of_nonneg_left (abs_le.mp (hV y)).1 hr
        rw [pow_succ]
        nlinarith only [hh',hp,hv,mul_nonneg hnon (mul_nonneg hr hhit)]
      have hh := tree.value_mono hpt
      rw [← hfix,tree.value_affine _ _ _ hnon] at hh
      rw [hittingValue,if_neg hxy]
      linarith only [hh]

theorem MinTreeVisit.discount_comparison {tree : TurnTree A} {q : A→X} {x y : X} {C : ℝ}
    (h : tree.MinTreeVisit q x y C) (g : X→A→ℝ) (V : X→ℝ) {M rate : ℝ}
    (hM : 0≤M) (hr : 0<rate) (hr' : rate≤1)
    (hpay : ∀ x a, |g x a|≤M) (hV : ∀ x, |V x|≤M)
    (hfix : ∀ x, V x=tree.value (fun l => rate*g x l+(1-rate)*V (x+q l))) :
    V x-V y≤2*M*rate*C := by
  have hlim : Tendsto (fun n : ℕ => 2*M*rate*C+2*M*(1-rate)^n) atTop (𝓝 (2*M*rate*C)) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).const_mul (2*M)
    simpa only [mul_zero,add_zero] using ht.const_add (2*M*rate*C)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n=>?_ )
  have hh := tree.discount_hitting_comparison q g V hM hr.le hr' hpay hV hfix x y n
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (tree.hittingValue_le_of_minPlan q y x n (h n)) (by positivity)) le_rfl)

theorem MaxTreeVisit.discount_comparison {tree : TurnTree A} {q : A→X} {x y : X} {C : ℝ}
    (h : tree.MaxTreeVisit q x y C) (g : X→A→ℝ) (V : X→ℝ) {M rate : ℝ}
    (hM : 0≤M) (hr : 0<rate) (hr' : rate≤1)
    (hpay : ∀ x a, |g x a|≤M) (hV : ∀ x, |V x|≤M)
    (hfix : ∀ x, V x=tree.value (fun l => rate*g x l+(1-rate)*V (x+q l))) :
    V y-V x≤2*M*rate*C := by
  have hfix' (x : X) : -V x=tree.dual.value (fun l=>rate*(-g x l)+(1-rate)*(-V (x+q l))) := by
    have he : (fun l=>rate*(-g x l)+(1-rate)*(-V (x+q l)))=fun l=> -(rate*g x l+(1-rate)*V (x+q l)) := by
      funext l; ring
    rw [he,tree.dual_value_neg,← hfix]
  have hlim : Tendsto (fun n : ℕ => 2*M*rate*C+2*M*(1-rate)^n) atTop (𝓝 (2*M*rate*C)) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).const_mul (2*M)
    simpa only [mul_zero,add_zero] using ht.const_add (2*M*rate*C)
  refine ge_of_tendsto hlim (Eventually.of_forall fun n=>?_ )
  have hh := tree.dual.discount_hitting_comparison q (fun x a=> -g x a) (fun x=> -V x) hM hr.le hr'
    (fun x a=>by simpa using hpay x a) (fun x=>by simpa using hV x) hfix' x y n
  rw [neg_sub_neg] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left (tree.dual_hittingValue_le_of_maxPlan q y x n (h n)) (by positivity)) le_rfl)

end TurnTree
end
end FiniteRange.Games
