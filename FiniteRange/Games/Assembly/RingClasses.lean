import FiniteRange.Games.Assembly.RingAmplify
import FiniteRange.Games.Assembly.WeakRate

/-! H8, H11. From rapid decay at the amplified exponent to each of the
three probability classes. -/
open Filter Real
namespace FiniteRange.Games.TailKind
open FiniteRange.Shared
noncomputable section

def priorPower : TailKind → ℕ
  | .strong i => i
  | _ => 0

def length : TailKind → ℝ → ℕ → ℝ
  | .strong _, _, n => log n/4
  | .weak, ν, n => log n ^ ν
  | .inverse, _, n => log (log n)

theorem length_top (r : TailKind) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (r.length ν) atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  cases r with
  | strong i => exact ht.atTop_div_const (by norm_num : (0:ℝ)<4)
  | weak => exact (tendsto_rpow_atTop hν).comp ht
  | inverse => exact tendsto_log_atTop.comp ht

theorem length_le (r : TailKind) {ν : ℝ} (hu : ν < 1) :
    ∀ᶠ n : ℕ in atTop, r.length ν n ≤ log n/4 := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  cases r with
  | strong i => exact Eventually.of_forall fun _ => le_rfl
  | weak =>
    have hz := (tendsto_rpow_atTop (sub_pos.mpr hu)).comp ht
    filter_upwards [hz.eventually (eventually_ge_atTop 4),
      ht.eventually (eventually_gt_atTop 0)] with n hn hp
    change 0 < log n at hp
    change 4 ≤ log n ^ (1-ν) at hn
    rw [rpow_sub hp,rpow_one] at hn
    change log n ^ ν ≤ log n/4
    linarith only [(le_div_iff₀ (rpow_pos_of_pos hp ν)).mp hn]
  | inverse =>
    filter_upwards [ht.eventually ((isLittleO_log_rpow_atTop one_pos).bound
      (by norm_num : (0:ℝ)<1/4)),ht.eventually (eventually_ge_atTop 1)] with n hn hp
    change 1 ≤ log n at hp
    simp only [Function.comp_apply,rpow_one,norm_of_nonneg (zero_le_one.trans hp),
      norm_of_nonneg (log_nonneg hp)] at hn
    change log (log n) ≤ log n/4
    linarith only [hn]

theorem amplified_small {r : TailKind} {ν : ℝ} (hν : 0 < ν) {f : ℕ → ℝ}
    (hf : Rapid atTop (fun n : ℕ => log n ^ r.priorPower * r.length ν n) f) :
    r.small atTop Nat.cast f := by
  cases r with
  | weak =>
    refine ⟨ν,hν,?_⟩
    simpa only [priorPower,pow_zero,one_mul,length,weight,if_neg hν.ne'] using hf
  | inverse =>
    refine ⟨0,rfl,?_⟩
    simpa only [priorPower,pow_zero,one_mul,length,weight,if_true] using hf
  | strong i =>
    rw [strong_iff]
    refine hf.change_time (φ := id) tendsto_id (by norm_num : (0:ℝ)<1/4) ?_
    filter_upwards with n
    simp only [priorPower,id_eq,length,pow_succ]
    exact le_of_eq (by ring)

end
end FiniteRange.Games.TailKind
