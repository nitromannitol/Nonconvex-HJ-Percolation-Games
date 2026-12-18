import FiniteRange.Games.Assembly.DyadicLength
import Mathlib.Analysis.PSeries

/-! H9. Two powers of the dyadic index pay for the entire countable
union even in the inverse logarithmic class. -/
open Filter Real
namespace FiniteRange.Games.TailKind
open FiniteRange.Shared
noncomputable section

def indexCost (k : ℕ) := ((k:ℝ)+1)^(-2:ℝ)

theorem indexCost_sum : Summable indexCost := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1)).comp_injective
    (Nat.succ_injective)
  exact hs.congr (fun k => by simp only [Function.comp_apply,Nat.cast_succ,indexCost])

private theorem slab_index {γ : ℝ} (hγ : 0 ≤ γ) (r : TailKind) {ν : ℝ} (hu : ν < 1) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      log ((k:ℝ)+1) ≤ 2*weight γ (r.slab ν N k) := by
  have hp : 0 < log 2 := log_pos one_lt_two
  obtain ⟨t,ht⟩ := eventually_atTop.mp ((loglog_le_weight tendsto_id hγ).and
    ((weight_top tendsto_id hγ).eventually (eventually_ge_atTop (-log (log 2)))))
  filter_upwards [r.slab_bounds hu,(r.start_top hu).eventually (eventually_ge_atTop (2*t)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (3*log 2))] with N hb hs hl k
  obtain ⟨_,_,hn,hlog⟩ := hb k
  have hk := le_mul_of_one_le_left (show 0 ≤ r.start ν N by unfold start; positivity)
    (one_le_pow₀ (n:=k) one_le_two)
  obtain ⟨h₁,h₂⟩ := ht (r.slab ν N k) (by linarith only [hs,hn,hk])
  change 3*log 2 ≤ log N at hl
  have he := log_le_log (by positivity : 0 < ((k:ℝ)+1)*log 2)
    (show ((k:ℝ)+1)*log 2 ≤ log (r.slab ν N k) by linarith only [hl,hlog])
  rw [log_mul (by positivity) hp.ne'] at he
  simp only [id_eq] at h₁ h₂
  linarith only [he,h₁,h₂]

theorem slab_decay {r : TailKind} {γ ν : ℝ} (hγ : 0 ≤ γ) (hu : ν < 1)
    {f : ℕ → ℝ} (hf : Rapid atTop (fun n : ℕ => weight γ n) f)
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      f (r.slab ν N k) ≤ indexCost k * exp (-A*weight γ N) := by
  obtain ⟨c,hc,hh⟩ := weight_lower hγ
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hf (4+A/c) (by positivity))
  filter_upwards [slab_index hγ r hu,r.slab_bounds hu,
    (r.start_top hu).eventually (eventually_ge_atTop (2*(t:ℝ))),
    tendsto_natCast_atTop_atTop.eventually hh] with N hi hb hs hl k
  obtain ⟨_,_,hn,hlog⟩ := hb k
  have hk := le_mul_of_one_le_left (show 0 ≤ r.start ν N by unfold start; positivity)
    (one_le_pow₀ (n:=k) one_le_two)
  have hl' := hl (r.slab ν N k) ((le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))).trans hlog)
  refine (ht (r.slab ν N k) (by exact_mod_cast
    (show (t:ℝ) ≤ r.slab ν N k by linarith only [hs,hn,hk]))).trans ?_
  rw [indexCost,rpow_def_of_pos (by positivity),← exp_add,exp_le_exp]
  have hh' := mul_le_mul_of_nonneg_left hl' (div_pos hA hc).le
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hh'
  linarith only [hi k,hh']

end
end FiniteRange.Games.TailKind
