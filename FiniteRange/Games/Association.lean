import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! ## C3: positive association of independent bits

The induction conditions on the first bit. The conditional expectations
are ordered in the same direction, so the covariance of the two-point
conditional means is nonnegative. This proves Harris's inequality here,
without an external association assumption.
-/

namespace FiniteRange.Games.Counterexample

noncomputable section

/-- Expectation over n independent Bernoulli bits, with the same probability
of true at each coordinate. -/
def bitExpectation (p : ℝ) : (n : ℕ) → ((Fin n → Bool) → ℝ) → ℝ
  | 0, f => f (fun i => Fin.elim0 i)
  | n+1, f => (1-p) * bitExpectation p n (fun ω => f (Fin.cons false ω)) +
      p * bitExpectation p n (fun ω => f (Fin.cons true ω))

theorem bitExpectation_mono {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) {f g : (Fin n → Bool) → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    bitExpectation p n f ≤ bitExpectation p n g := by
  induction n with
  | zero => exact h _
  | succ n ih =>
    rw [bitExpectation,bitExpectation]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun ω => h _)) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (ih (fun ω => h _)) hp)

theorem bitExpectation_neg (p : ℝ) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    bitExpectation p n (fun ω => -f ω) = -bitExpectation p n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bitExpectation,bitExpectation,ih,ih]
    ring

theorem association_increasing {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (f g : (Fin n → Bool) → ℝ) (hf : Monotone f) (hg : Monotone g) :
    bitExpectation p n f * bitExpectation p n g ≤
      bitExpectation p n (fun ω => f ω*g ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let f₀ := fun ω : Fin n → Bool => f (Fin.cons false ω)
    let f₁ := fun ω : Fin n → Bool => f (Fin.cons true ω)
    let g₀ := fun ω : Fin n → Bool => g (Fin.cons false ω)
    let g₁ := fun ω : Fin n → Bool => g (Fin.cons true ω)
    have hf₀ : Monotone f₀ := fun a b hab => hf (Fin.cons_le_cons.mpr ⟨le_rfl,hab⟩)
    have hf₁ : Monotone f₁ := fun a b hab => hf (Fin.cons_le_cons.mpr ⟨le_rfl,hab⟩)
    have hg₀ : Monotone g₀ := fun a b hab => hg (Fin.cons_le_cons.mpr ⟨le_rfl,hab⟩)
    have hg₁ : Monotone g₁ := fun a b hab => hg (Fin.cons_le_cons.mpr ⟨le_rfl,hab⟩)
    have hF : bitExpectation p n f₀ ≤ bitExpectation p n f₁ :=
      bitExpectation_mono hp hp' n (fun ω => hf (Fin.cons_le_cons.mpr ⟨by decide,le_rfl⟩))
    have hG : bitExpectation p n g₀ ≤ bitExpectation p n g₁ :=
      bitExpectation_mono hp hp' n (fun ω => hg (Fin.cons_le_cons.mpr ⟨by decide,le_rfl⟩))
    have h₀ := ih f₀ g₀ hf₀ hg₀
    have h₁ := ih f₁ g₁ hf₁ hg₁
    have hcov := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp'))
      (mul_nonneg (sub_nonneg.mpr hF) (sub_nonneg.mpr hG))
    rw [bitExpectation,bitExpectation,bitExpectation]
    change ((1-p)*bitExpectation p n f₀+p*bitExpectation p n f₁) *
      ((1-p)*bitExpectation p n g₀+p*bitExpectation p n g₁) ≤
      (1-p)*bitExpectation p n (fun ω => f₀ ω*g₀ ω) +
        p*bitExpectation p n (fun ω => f₁ ω*g₁ ω)
    calc
      _ ≤ (1-p)*(bitExpectation p n f₀*bitExpectation p n g₀) +
          p*(bitExpectation p n f₁*bitExpectation p n g₁) := by nlinarith only [hcov]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left h₁ hp)

theorem association_decreasing {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (n : ℕ) (f g : (Fin n → Bool) → ℝ) (hf : Antitone f) (hg : Antitone g) :
    bitExpectation p n f * bitExpectation p n g ≤
      bitExpectation p n (fun ω => f ω*g ω) := by
  have h := association_increasing hp hp' n (fun ω => -f ω) (fun ω => -g ω)
    (fun a b hab => neg_le_neg (hf hab)) (fun a b hab => neg_le_neg (hg hab))
  simpa only [bitExpectation_neg,neg_mul_neg] using h

end
end FiniteRange.Games.Counterexample
