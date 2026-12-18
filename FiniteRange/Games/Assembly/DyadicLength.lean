import FiniteRange.Games.Assembly.RingClasses
import FiniteRange.Games.Assembly.WeightLower

/-! H9. Eligibility of all integer scales for the simultaneous
exterior and spatial tests. -/
open Filter Real
namespace FiniteRange.Games.TailKind
noncomputable section

def start (r : TailKind) (ν : ℝ) (N : ℕ) := (N:ℝ)*exp (-2*r.length ν N)

def slab (r : TailKind) (ν : ℝ) (N k : ℕ) := ⌊2^k*r.start ν N⌋₊

theorem start_top (r : TailKind) {ν : ℝ} (hu : ν < 1) :
    Tendsto (r.start ν) atTop atTop := by
  have ht := tendsto_exp_atTop.comp
    ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ) < 1/2)).mpr
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [r.length_le hu,eventually_gt_atTop 0] with n hn hn'
  change exp (1/2*log n) ≤ (n:ℝ)*exp (-2*r.length ν n)
  rw [← log_le_log_iff (exp_pos _) (by positivity), log_exp,
    log_mul (by positivity) (exp_pos _).ne',log_exp]
  linarith only [hn]

theorem slab_bounds (r : TailKind) {ν : ℝ} (hu : ν < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 0 < r.slab ν N k ∧
      (r.slab ν N k:ℝ) ≤ 2^k*r.start ν N ∧ 2^k*r.start ν N ≤ 2*r.slab ν N k ∧
      log N/3 + (k:ℝ)*log 2 ≤ log (r.slab ν N k) := by
  filter_upwards [r.length_le hu,eventually_gt_atTop 0,
    (r.start_top hu).eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (6*log 2))] with N hL hn hs hl k
  have hp : 0 < (N:ℝ) := by positivity
  have ht : 2 ≤ 2^k*r.start ν N :=
    hs.trans (le_mul_of_one_le_left (by linarith only [hs]) (one_le_pow₀ one_le_two))
  have hpos : 0 < 2^k*r.start ν N := by linarith only [ht]
  have h : 2^k*r.start ν N ≤ 2*r.slab ν N k := by
    unfold slab
    linarith only [ht,Nat.lt_floor_add_one (2^k*r.start ν N)]
  have ha : 0 < (r.slab ν N k:ℝ) := by linarith only [h,hpos]
  refine ⟨by exact_mod_cast ha,Nat.floor_le hpos.le,h,?_⟩
  have hh := log_le_log hpos h
  unfold start at hh
  rw [log_mul (by positivity) (by positivity),log_pow,log_mul hp.ne' (exp_pos _).ne',
    log_exp,log_mul (by norm_num) ha.ne'] at hh
  change 6*log 2 ≤ log N at hl
  linarith only [hh,hl,hL]

theorem length_cost {r : TailKind} {γ ν : ℝ} (hg : r.accepts γ) (hv : ν ≤ γ ∨ r ≠ .weak) :
    ∀ᶠ N : ℕ in atTop, r.length ν N ≤ weight γ N := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with N hn
  change 1 ≤ log N at hn
  cases r with
  | weak =>
    change 0 < γ at hg
    rw [length,weight,if_neg hg.ne']
    exact rpow_le_rpow_of_exponent_le hn (hv.resolve_right (not_not.mpr rfl))
  | inverse =>
    change γ = 0 at hg
    simp [hg,length,weight]
  | strong i =>
    change γ = (i:ℝ)+1 at hg
    rw [length,weight,hg,if_neg (by positivity),← Nat.cast_succ,rpow_natCast]
    exact le_trans (by linarith only [hn] : log N/4 ≤ log N)
      (le_self_pow₀ hn (Nat.succ_ne_zero _))

end
end FiniteRange.Games.TailKind
