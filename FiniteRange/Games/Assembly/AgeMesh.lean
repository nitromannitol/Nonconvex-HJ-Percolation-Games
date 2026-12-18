import FiniteRange.Games.Comparison
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity

/-! H8–H10. A bounded number of deterministic ages suffice on any
fixed proportional interval. All bounds hold simultaneously in the field. -/
open Filter
namespace FiniteRange.Games
noncomputable section

theorem age_mesh {a A ε M : ℝ} (ha : 0 < a) (_hA : 0 < A) (he : 0 < ε) (hM : 0 ≤ M) :
    ∃ K : ℕ, ∀ᶠ R : ℝ in atTop, ∃ F : Finset ℕ, F.card ≤ K ∧
      (∀ n ∈ F, 0 < n ∧ a/2*R ≤ n ∧ (n:ℝ) ≤ A*R) ∧
      ∀ k : ℕ, a*R ≤ k → (k:ℝ) ≤ A*R →
        ∃ n ∈ F, ∃ l : ℕ, k=n+l ∧ 2*M*l ≤ ε*(k:ℝ) := by
  classical
  let δ := min (a/2) (ε*a/(2*M+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hcost : 2*M*δ ≤ ε*a := by
    have hh := (le_div_iff₀ (show 0 < 2*M+1 by positivity)).mp
      (show δ ≤ ε*a/(2*M+1) from min_le_right _ _)
    linarith only [hh,hδ]
  obtain ⟨K,hK⟩ := exists_nat_gt (2*A/δ)
  refine ⟨K,?_⟩
  filter_upwards [eventually_ge_atTop (2/δ)] with R hR
  have hR0 := (show 0 < 2/δ by positivity).trans_le hR
  let t := ⌊δ*R⌋₊
  have ht : δ*R/2 ≤ (t:ℝ) := by
    linarith only [(div_le_iff₀ hδ).mp hR,show δ*R < (t:ℝ)+1 from Nat.lt_floor_add_one _]
  have ht0 : 0 < t := by exact_mod_cast (show 0 < (t:ℝ) from (by positivity : 0 < δ*R/2).trans_le ht)
  let S := (Finset.range K).image (fun i => i*t)
  let F := S.filter (fun n : ℕ => a/2*R ≤ (n:ℝ) ∧ (n:ℝ) ≤ A*R)
  have hL : 0 < a/2*R := by positivity
  refine ⟨F,(Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (Finset.card_range K).le),
    fun n hn => ?_,?_⟩
  · have hh := (Finset.mem_filter.mp hn).2
    exact ⟨by exact_mod_cast (hL.trans_le hh.1),hh⟩
  intro k hk hk'
  have hKt : k < K*t := by
    have h₁ := mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hK) hR0
    have h₂ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) K)
    exact_mod_cast (show (k:ℝ) < (K:ℝ)*t by linarith only [hk',h₁,h₂])
  let n := k/t*t
  let l := k%t
  have heq : k = n+l := by simpa only [n,l,mul_comm t] using (Nat.div_add_mod k t).symm
  have hkn : (k:ℝ) = n+(l:ℝ) := by exact_mod_cast heq
  have hl : (l:ℝ) ≤ δ*R :=
    (Nat.cast_le.mpr (Nat.mod_lt k ht0).le).trans (Nat.floor_le (by positivity))
  refine ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k/t,
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul ht0).mpr hKt),rfl⟩,?_,?_⟩,l,heq,?_⟩
  · linarith only [hkn,hk,hl,mul_le_mul_of_nonneg_right
      (show δ ≤ a/2 from min_le_left _ _) hR0.le]
  · linarith only [hkn,hk',Nat.cast_nonneg (α := ℝ) l]
  · linarith only [mul_le_mul_of_nonneg_right hcost hR0.le,
      mul_le_mul_of_nonneg_left hk he.le,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*M by positivity)]

end
end FiniteRange.Games
