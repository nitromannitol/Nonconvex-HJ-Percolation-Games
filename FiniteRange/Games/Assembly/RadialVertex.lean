import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! H11's all-directions radial height bound removes the ordered-cone
shift. The inner radius remains a fixed positive fraction of s. -/
namespace FiniteRange.Games
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] {X : Type*}

theorem radial_vertex_without_shift {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ (pos : X → E) (center : E) (W : X → ℝ) {s R e : ℝ},
      0 < s → s ≤ R → e ≤ δ*s/8 →
      (∀ x, ‖pos x-center‖ ≤ R → W x ≤ e+C*‖pos x-center‖) →
      ∀ x, ‖pos x-center‖ < a*s → ‖pos x-center‖ ≤ s ∧ W x < δ*s/4 := by
  let a := min (1/2) (δ/(16*(C+1)))
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a ≤ 1/2 := min_le_left _ _
  have hCa : C*a ≤ δ/16 := by
    have hm := mul_le_mul_of_nonneg_left (min_le_right (1/2) (δ/(16*(C+1))))
      (show 0 ≤ C+1 by linarith)
    have he : (C+1)*(δ/(16*(C+1)))=δ/16 := by field_simp
    rw [he] at hm
    change (C+1)*a ≤ _ at hm
    linarith
  refine ⟨a,ha,?_⟩
  intro pos center W s R e hs hR he hw x hx
  have hdist : ‖pos x-center‖ ≤ s := hx.le.trans (by nlinarith [mul_le_mul_of_nonneg_right ha' hs.le])
  have hW := hw x (hdist.trans hR)
  exact ⟨hdist,by nlinarith [mul_le_mul_of_nonneg_left hx.le hC,
    mul_le_mul_of_nonneg_right hCa hs.le,mul_pos hδ hs]⟩

end
end FiniteRange.Games
