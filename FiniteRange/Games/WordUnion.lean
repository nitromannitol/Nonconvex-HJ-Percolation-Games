import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! S3: weighted union bound over all finite words. Summing over the length
uses the geometric series of the total per-letter weight; this is
equivalent to summing over ordinary and exceptional counts separately. -/

open MeasureTheory Filter
open scoped ENNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finite_word_weights (weight : A → ℝ) (n : ℕ) :
    (∑ w : Fin n → A, ∏ i, weight (w i)) = (∑ a : A, weight a)^n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => weight a)]
  simp

/-- If the error probability for a word is bounded by the product of
individual nonnegative letter weights times C, then the error over all
lengths is at most C divided by one minus the sum of the letter weights. -/
theorem all_words_union_bound (weight : A → ℝ) (hw : ∀ a, 0≤weight a)
    (hs : (∑ a : A, weight a)<1) {C : ℝ} (hC : 0≤C)
    (E : (n : ℕ) → (Fin n → A) → Set Ω)
    (hE : ∀ n w, μ.real (E n w) ≤ C*∏ i, weight (w i)) :
    μ.real (⋃ n, ⋃ w : Fin n → A, E n w) ≤ C/(1-(∑ a : A, weight a)) := by
  let r := ∑ a : A, weight a
  have hr₀ : 0≤r := Finset.sum_nonneg (fun a _ => hw a)
  have hr₁ : r<1 := hs
  have hlen (n : ℕ) : μ.real (⋃ w : Fin n → A, E n w) ≤ C*r^n := by
    calc
      _ ≤ ∑ w : Fin n → A, μ.real (E n w) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ w : Fin n → A, C*∏ i, weight (w i) :=
        Finset.sum_le_sum (fun w _ => hE n w)
      _ = _ := by rw [← Finset.mul_sum,finite_word_weights]
  have hsum : Summable (fun n : ℕ => C*r^n) :=
    (summable_geometric_of_lt_one hr₀ hr₁).mul_left C
  have ht : (∑' n : ℕ, ENNReal.ofReal (C*r^n)) =
      ENNReal.ofReal (C/(1-r)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg hC (pow_nonneg hr₀ n)) hsum,
      tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr₁,div_eq_mul_inv]
  have hprob : μ (⋃ n, ⋃ w : Fin n → A, E n w) ≤ ENNReal.ofReal (C/(1-r)) := by
    apply (measure_iUnion_le _).trans
    rw [← ht]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hlen n)
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hC (by linarith)))

end
end FiniteRange.Games
