import FiniteRange.HJ.Definitions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Continuous nondecreasing radial bounds for HJ H1 and G10. Continuous
ramps activate only beyond the corresponding coercivity threshold. At a
bounded radius all sums below are finite. -/
open Filter Topology Finset
namespace FiniteRange.HJ
noncomputable section

def rampSum (a b : ℕ → ℝ) (t : ℝ) :=
  ∑' n : ℕ, a n * min 1 (max 0 (t-b n))

variable {a b : ℕ → ℝ}

theorem rampSum_cut (a : ℕ → ℝ) (hb : ∀ n : ℕ, (n:ℝ) ≤ b n) {t : ℝ} {N : ℕ}
    (ht : t ≤ N) :
    rampSum a b t = ∑ n ∈ range N, a n * min 1 (max 0 (t-b n)) := by
  apply tsum_eq_sum
  intro n hn
  have h : (N:ℝ) ≤ n := by exact_mod_cast (not_lt.mp (mt mem_range.mpr hn))
  rw [max_eq_left (by linarith [hb n] : t-b n ≤ 0),min_eq_right zero_le_one,mul_zero]

theorem rampSum_continuous (a : ℕ → ℝ) (hb : ∀ n : ℕ, (n:ℝ) ≤ b n) :
    Continuous (rampSum a b) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have h : Continuous (fun s : ℝ => ∑ n ∈ range N, a n * min 1 (max 0 (s-b n))) := by
    apply continuous_finsetSum
    intro i _
    fun_prop
  exact h.continuousAt.congr_of_eventuallyEq
    ((show ∀ᶠ s : ℝ in 𝓝 t, s < N from gt_mem_nhds hN).mono fun _ hs => rampSum_cut a hb hs.le)

theorem rampSum_mono (ha : ∀ n, 0 ≤ a n) (hb : ∀ n : ℕ, (n:ℝ) ≤ b n) :
    Monotone (rampSum a b) := by
  intro t s hts
  obtain ⟨N,hN⟩ := exists_nat_gt s
  rw [rampSum_cut a hb (hts.trans hN.le),rampSum_cut a hb hN.le]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hts _))) (ha i)

theorem rampSum_lower (ha : ∀ n, 0 ≤ a n) (hb : ∀ n : ℕ, (n:ℝ) ≤ b n)
    {t : ℝ} {n : ℕ} (ht : b n + 1 ≤ t) : a n ≤ rampSum a b t := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hn : n < N := by exact_mod_cast (show (n:ℝ) < N by linarith [hb n])
  rw [rampSum_cut a hb hN.le]
  have hle : 1 ≤ max 0 (t-b n) := le_max_of_le_right (by linarith)
  calc
    _ = a n * min 1 (max 0 (t-b n)) := by rw [min_eq_left hle,mul_one]
    _ ≤ _ := single_le_sum (f := fun i => a i * min 1 (max 0 (t-b i)))
      (fun i _ => mul_nonneg (ha i) (le_min zero_le_one (le_max_left _ _))) (mem_range.mpr hn)

theorem rampSum_units (hb : ∀ n : ℕ, (n:ℝ) ≤ b n) :
    Tendsto (rampSum (fun _ => 1) b) atTop atTop := by
  apply (rampSum_mono (fun _ => zero_le_one) hb).tendsto_atTop_atTop
  intro r
  obtain ⟨N,hN⟩ := exists_nat_gt r
  obtain ⟨T,hT⟩ := ((Set.finite_range (fun i : Fin N => b i + 1))).bddAbove
  obtain ⟨K,hK⟩ := exists_nat_gt (max T N)
  have hn : N ≤ K := by exact_mod_cast ((le_max_right T (N:ℝ)).trans hK.le)
  refine ⟨T,hN.le.trans ?_⟩
  rw [rampSum_cut _ hb ((le_max_left _ _).trans hK.le)]
  calc
    _ = ∑ _i ∈ range N, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ range N, (1:ℝ) * min 1 (max 0 (T-b i)) := by
      apply sum_le_sum
      intro i hi
      have hh : b i + 1 ≤ T := hT (Set.mem_range_self (f := fun j : Fin N => b j + 1)
        ⟨i,mem_range.mp hi⟩)
      rw [one_mul]
      exact le_min le_rfl (le_max_of_le_right (by linarith))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn)
      (fun i _ _ => mul_nonneg zero_le_one (le_min zero_le_one (le_max_left _ _)))

end
end FiniteRange.HJ
