import FiniteRange.Games.Assembly.DiscountRate
import Mathlib.Analysis.PSeries

/-! H10. The deterministic ages floor(exp(sqrt j)) have ratio tending
to one, and every allowed logarithmic tail is summable along them. -/
open Filter Real FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section

def stretchedAge (j : ℕ) : ℕ := ⌊exp (sqrt (j:ℝ))⌋₊

theorem stretchedAge_pos (j : ℕ) : 0<stretchedAge j := by
  have h : 1≤stretchedAge j := Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_exp (sqrt_nonneg _))
  omega

theorem stretchedAge_mono : Monotone stretchedAge := by
  intro j k hjk
  unfold stretchedAge
  exact Nat.floor_mono (exp_le_exp.mpr (sqrt_le_sqrt (by exact_mod_cast hjk)))

private theorem sqrt_age_top : Tendsto (fun j : ℕ => sqrt (j:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private theorem exp_age_top : Tendsto (fun j : ℕ => exp (sqrt (j:ℝ))) atTop atTop :=
  tendsto_exp_atTop.comp sqrt_age_top

theorem stretchedAge_top : Tendsto stretchedAge atTop atTop :=
  tendsto_nat_floor_atTop.comp exp_age_top

theorem stretchedAge_gap : ∀ δ>0, ∀ᶠ j : ℕ in atTop,
    (stretchedAge (j+1):ℝ)≤(1+δ)*stretchedAge j := by
  intro δ hδ
  let c := log (1+δ/2)
  have hc : 0<c := log_pos (by linarith only [hδ])
  have hce : exp c=1+δ/2 := exp_log (by positivity)
  filter_upwards [sqrt_age_top.eventually (eventually_ge_atTop (1/(2*c))),
    (tendsto_natCast_atTop_atTop.comp stretchedAge_top).eventually
      (eventually_ge_atTop ((2+δ)/δ))] with j hj hsize
  have hsq : sqrt ((j+1:ℕ):ℝ)≤sqrt (j:ℝ)+c := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    have hh := (div_le_iff₀ (by positivity : 0<2*c)).mp hj
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α:=ℝ) j),hh,sq_nonneg c]
  have he := exp_le_exp.mpr hsq
  rw [exp_add,hce] at he
  have hfloor := Nat.floor_le (by positivity : 0≤exp (sqrt ((j+1:ℕ):ℝ)))
  have hjfloor := Nat.lt_floor_add_one (exp (sqrt (j:ℝ)))
  change exp (sqrt (j:ℝ))<(stretchedAge j:ℝ)+1 at hjfloor
  have hmul := mul_le_mul_of_nonneg_right hjfloor.le (show 0≤1+δ/2 by positivity)
  have hsize' := (div_le_iff₀ hδ).mp hsize
  change (stretchedAge (j+1):ℝ)≤_
  have hh : (stretchedAge (j+1):ℝ)≤exp (sqrt (j:ℝ))*(1+δ/2) :=
    hfloor.trans he
  simp only [Function.comp_apply] at hsize'
  nlinarith only [hh,hmul,hsize']

theorem stretchedAge_log_lower : ∀ᶠ j : ℕ in atTop,
    sqrt (j:ℝ)/2≤log (stretchedAge j:ℝ) := by
  filter_upwards [exp_age_top.eventually (block_age_log_lower one_pos)] with j hj
  simpa only [one_mul,log_exp,stretchedAge] using hj.2

theorem TailKind.summable_stretched {r : TailKind} {f : ℕ→ℝ}
    (hf : r.small atTop Nat.cast f) (hn : ∀ n, 0≤f n) :
    Summable (fun j => f (stretchedAge j)) := by
  obtain ⟨γ,hγ,h⟩ := hf
  have hs : Summable (fun j : ℕ => (j:ℝ)^(-2:ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hs
  rcases (TailKind.nonneg hγ).eq_or_lt with heq | hpos
  · subst γ
    filter_upwards [stretchedAge_top.eventually (h 8 (by norm_num)),stretchedAge_log_lower,
      eventually_gt_atTop (0:ℕ),
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (4*log 2))] with j hj hlog hj0 hlarge
    have hjpos : 0<(j:ℝ) := by exact_mod_cast hj0
    have hsqrt : 0<sqrt (j:ℝ)/2 := by positivity
    have hh := log_le_log hsqrt hlog
    rw [log_div (by positivity : sqrt (j:ℝ)≠0) (by norm_num : (2:ℝ)≠0),
      sqrt_eq_rpow,log_rpow hjpos] at hh
    simp only [Function.comp_apply] at hlarge
    simp only [TailKind.weight,if_true] at hj
    rw [Real.norm_of_nonneg (hn _),rpow_def_of_pos hjpos]
    exact hj.trans (exp_le_exp.mpr (by linarith only [hh,hlarge]))
  · let C := (1/2:ℝ)^γ
    have hC : 0<C := by dsimp [C]; positivity
    have ho := (isLittleO_log_rpow_atTop (half_pos hpos)).bound (show 0<C/2 by positivity)
    filter_upwards [stretchedAge_top.eventually (h 1 one_pos),stretchedAge_log_lower,
      eventually_gt_atTop (0:ℕ),
      tendsto_natCast_atTop_atTop.eventually ho,
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 0)]
      with j hj hlog hj0 hsmall hlog0
    have hjpos : 0<(j:ℝ) := by exact_mod_cast hj0
    simp only [Function.comp_apply] at hlog0
    rw [Real.norm_of_nonneg hlog0,Real.norm_of_nonneg (by positivity : 0≤(j:ℝ)^(γ/2))] at hsmall
    have hpower := rpow_le_rpow (by positivity : 0≤sqrt (j:ℝ)/2) hlog hpos.le
    have he : (sqrt (j:ℝ)/2)^γ=C*(j:ℝ)^(γ/2) := by
      rw [show sqrt (j:ℝ)/2=(1/2:ℝ)*sqrt (j:ℝ) by ring,
        mul_rpow (by norm_num : (0:ℝ)≤1/2) (sqrt_nonneg _),sqrt_eq_rpow,
        ← rpow_mul hjpos.le,show (1/2:ℝ)*γ=γ/2 by ring]
    rw [he] at hpower
    simp only [TailKind.weight,if_neg hpos.ne'] at hj
    rw [Real.norm_of_nonneg (hn _),rpow_def_of_pos hjpos]
    exact hj.trans (exp_le_exp.mpr (by linarith only [hsmall,hpower]))

end
end FiniteRange.Games
