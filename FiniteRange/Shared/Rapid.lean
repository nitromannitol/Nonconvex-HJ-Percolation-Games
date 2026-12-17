import FiniteRange.Shared.Rare
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Rapid decay relative to a diverging exponent. For the strong classes the
exponent is the l-th power of the natural logarithm. -/
open Filter Real
namespace FiniteRange.Shared
noncomputable section

variable {ι κ : Type*} {F : Filter ι} {G : Filter κ} {L f g : ι → ℝ}

def Rapid (F : Filter ι) (L f : ι → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ t in F, f t ≤ exp (-A * L t)

theorem Rapid.mono (hg : Rapid F L g) (h : ∀ᶠ t in F, f t ≤ g t) : Rapid F L f :=
  fun A hA => (h.and (hg A hA)).mono fun _ h' => h'.1.trans h'.2

theorem Rapid.absorb (hf : Rapid F L f) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ t in F, g t ≤ exp (C * L t) * f t) : Rapid F L g := by
  intro A hA
  filter_upwards [h,hf (A+C) (by linarith)] with t ht hf'
  refine ht.trans ((mul_le_mul_of_nonneg_left hf' (exp_pos _).le).trans ?_)
  rw [← exp_add]
  exact (exp_le_exp.mpr (by linarith))

theorem Rapid.add (hL : Tendsto L F atTop) (hf : Rapid F L f) (hg : Rapid F L g) :
    Rapid F L (fun t => f t + g t) := by
  intro A hA
  filter_upwards [hf (A+1) (by linarith),hg (A+1) (by linarith),
    hL.eventually (eventually_ge_atTop 1)] with t h₁ h₂ ht
  have he : (2 : ℝ) ≤ exp (L t) := by linarith [add_one_le_exp (L t)]
  calc
    _ ≤ 2 * exp (-(A+1) * L t) := by linarith
    _ ≤ exp (L t) * exp (-(A+1) * L t) := mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith

theorem Rapid.change_time (hf : Rapid F L f) {φ : κ → ι} (hφ : Tendsto φ G F)
    {K : κ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ᶠ t in G, c * K t ≤ L (φ t)) :
    Rapid G K (fun t => f (φ t)) := by
  intro A hA
  filter_upwards [h, hφ.eventually (hf (A/c) (div_pos hA hc))] with t ht h'
  refine h'.trans (exp_le_exp.mpr ?_)
  rw [neg_mul, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left ht hA.le]

theorem Rapid.vanish (hf : Rapid F L f) (hL : Tendsto L F atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in F, f t < ε := by
  filter_upwards [hf 1 one_pos, hL.eventually (eventually_gt_atTop (-log ε))] with t h ht
  exact h.trans_lt ((lt_log_iff_exp_lt hε).mp (by linarith))

def rapidRate [F.NeBot] (hL : Tendsto L F atTop) : Rate F where
  small := Rapid F L
  zero := fun _ _ => Eventually.of_forall fun _ => (exp_pos _).le
  mono h hg := hg.mono h
  add := Rapid.add hL
  proper h := by
    obtain ⟨_, hx⟩ := (Rapid.vanish h hL one_pos).exists
    exact lt_irrefl (1 : ℝ) hx

def LogTail (l : ℕ) (f : ℝ → ℝ) := Rapid atTop (fun t => log t ^ l) f

theorem logPower_tendsto {l : ℕ} (hl : l ≠ 0) :
    Tendsto (fun t => log t ^ l) atTop atTop :=
  (tendsto_pow_atTop hl).comp tendsto_log_atTop

end
end FiniteRange.Shared
