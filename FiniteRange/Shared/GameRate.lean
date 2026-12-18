import FiniteRange.Shared.LogTail
import FiniteRange.Shared.Convergence

/-! Games §3 and §5.3. One family of filters for the stretched-log,
strong and all inverse-logarithmic probability bounds. The weak case may
decrease its power when absorbing a fixed leading constant. -/
open Filter Real
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

inductive TailKind
  | weak
  | strong (i : ℕ)
  | inverse

namespace TailKind
variable {ι : Type*} {F : Filter ι} {T f g : ι → ℝ} {γ β : ℝ} {r : TailKind}

/-- The index i in strong i is the power minus one. -/
def accepts : TailKind → ℝ → Prop
  | weak, a => 0 < a
  | strong i, a => a = (i:ℝ)+1
  | inverse, a => a = 0

def weight (γ t : ℝ) := if γ = 0 then log (log t) else (log t)^γ

def small (r : TailKind) (F : Filter ι) (T f : ι → ℝ) :=
  ∃ γ, r.accepts γ ∧ Rapid F (fun n => weight γ (T n)) f

theorem nonneg (hr : r.accepts γ) : 0 ≤ γ := by
  cases r <;> simp only [accepts] at hr
  · exact hr.le
  · rw [hr]; positivity
  · exact hr.ge

theorem choose_power (r : TailKind) : ∃ γ, r.accepts γ := by
  cases r with
  | weak => exact ⟨1,one_pos⟩
  | strong i => exact ⟨_,rfl⟩
  | inverse => exact ⟨_,rfl⟩

theorem weight_top (hT : Tendsto T F atTop) (hγ : 0 ≤ γ) :
    Tendsto (fun n => weight γ (T n)) F atTop := by
  rcases hγ.eq_or_lt with h | h
  · simp only [weight,h.symm,if_true]
    exact tendsto_log_atTop.comp (tendsto_log_atTop.comp hT)
  simp only [weight,if_neg h.ne']
  exact (tendsto_rpow_atTop h).comp (tendsto_log_atTop.comp hT)

theorem weaken (hT : Tendsto T F atTop) (hγ : r.accepts γ) (hβ : r.accepts β)
    (hle : β ≤ γ) (hf : Rapid F (fun n => weight γ (T n)) f) :
    Rapid F (fun n => weight β (T n)) f := by
  by_cases heq : γ = β
  · rwa [← heq]
  have hb : 0 < β := by
    cases r <;> simp only [accepts] at hγ hβ
    · exact hβ
    all_goals exact (heq (hγ.trans hβ.symm)).elim
  refine hf.change_time (φ := id) tendsto_id one_pos ?_
  filter_upwards [(tendsto_log_atTop.comp hT).eventually (eventually_ge_atTop 1)] with n hn
  simp only [weight,if_neg hb.ne',if_neg (hb.trans_le hle).ne',id_eq,one_mul]
  exact rpow_le_rpow_of_exponent_le hn hle

def rate [F.NeBot] (r : TailKind) (hT : Tendsto T F atTop) : Rate F where
  small := r.small F T
  zero := by
    obtain ⟨a,ha⟩ := r.choose_power
    exact ⟨a,ha,fun _ _ => Eventually.of_forall fun _ => (exp_pos _).le⟩
  mono h hg := by
    obtain ⟨a,ha,hh⟩ := hg
    exact ⟨a,ha,hh.mono h⟩
  add hf hg := by
    obtain ⟨a,ha,hf'⟩ := hf
    obtain ⟨b,hb,hg'⟩ := hg
    have hm : r.accepts (min a b) := by
      rcases le_total a b with he | he
      · rwa [min_eq_left he]
      rwa [min_eq_right he]
    exact ⟨_,hm,Rapid.add (weight_top hT (nonneg hm))
      (weaken hT ha hm (min_le_left _ _) hf') (weaken hT hb hm (min_le_right _ _) hg')⟩
  proper h := by
    obtain ⟨a,ha,hf⟩ := h
    obtain ⟨_,hh⟩ := (hf.vanish (weight_top hT (nonneg ha)) one_pos).exists
    exact lt_irrefl (1:ℝ) hh

theorem small.vanish (hf : r.small F T f) (hT : Tendsto T F atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in F, f n < ε := by
  obtain ⟨γ,hγ,h⟩ := hf
  exact h.vanish (weight_top hT (nonneg hγ)) he

theorem strong_iff (i : ℕ) :
    (strong i).small F T f ↔ Rapid F (fun n => log (T n)^(i+1)) f := by
  have he (t : ℝ) : weight ((i:ℝ)+1) t = log t ^ (i+1) := by
    rw [weight,if_neg (by positivity),← Nat.cast_succ,rpow_natCast]
  simp only [small,accepts,exists_eq_left,he]

theorem inverse_iff (hT : Tendsto T F atTop) :
    inverse.small F T f ↔ ∀ A : ℝ, 0 < A → ∀ᶠ n in F, f n ≤ log (T n)^(-A) := by
  simp only [small,accepts,exists_eq_left,weight,if_true,Rapid]
  apply forall_congr'
  intro A
  apply forall_congr'
  intro _
  apply eventually_congr
  filter_upwards [(tendsto_log_atTop.comp hT).eventually (eventually_gt_atTop 0)] with n hn
  rw [rpow_def_of_pos (show 0 < log (T n) from hn),mul_comm]

end TailKind
end
end FiniteRange.Games
