import FiniteRange.Games.Assembly.TrialScale
import FiniteRange.Games.Assembly.BoundaryWitness

/-! H9. Two deterministic checks at the selected scale. -/
open Set Filter
open scoped RealInnerProductSpace
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

theorem exterior_floor {s x T R B : ℝ} (hs : 2 ≤ s) (hB : 0 ≤ B) (hx : x ≤ R)
    (ht : T ≤ 1*(1*s)/2) (hfit : ∀ l, 1*s ≤ l → R+l ≤ B*(1*l/2)) :
    T ≤ (⌊s⌋₊:ℝ) ∧ x ≤ B*(⌊s⌋₊:ℝ) := by
  have hf : s/2 ≤ (⌊s⌋₊:ℝ) := by linarith only [hs,Nat.lt_floor_add_one s]
  refine ⟨by linarith only [ht,hf],?_⟩
  linarith only [hx,hs,hfit s (by simp),mul_le_mul_of_nonneg_left hf hB]

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem cap_from_modulus (pos : X → E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {z : X} {W : X → ℝ} {K : Set E} {A C B H δ w v : ℝ}
    (hA : 2 ≤ A) (hc : 1 ≤ C) (hc' : C+1 ≤ A-1)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hH : 2 ≤ H) (hw : 2 ≤ w)
    (hw' : 2*A ≤ w) (hv : 1 ≤ v) (hlarge : 4*A*B ≤ w*v)
    (hb : ∀ q ∈ K, ‖q‖ ≤ A)
    (hcover : ∀ x : E, ∃ y, ‖pos y-x‖ ≤ B)
    (hm : ∀ x, dist x z ≤ w^2*v → W x ≤ v+C*dist x z)
    (hh : ∀ x, w*v/H ≤ dist x z → dist x z ≤ H*(w*v) →
      ∀ q ∈ K, ⟪q,pos x-pos z⟫+2*δ*dist x z ≤ W x) :
    ∀ q ∈ K, ‖q‖ ≤ A-1 := by
  have hA' : 0 ≤ A := by linarith only [hA]
  have hC := zero_le_one.trans hc
  have hv' := zero_lt_one.trans_le hv
  have hw₀ : 0 < w := by linarith only [hw]
  have hAB := mul_le_mul_of_nonneg_right hA hB
  apply boundary_radial_cap pos hdist z W hA' (by linarith only [hA]) hC hB hv'.le hδ
    (mul_pos hw₀ hv') hH (by linarith only [hlarge,hAB,hB]) _ hb hcover _ hh
  · apply (div_le_iff₀ (by positivity : 0 < w*v)).mpr
    have hm₁ := mul_le_mul_of_nonneg_right (show C ≤ A by linarith only [hc']) hB
    have hm₂ := mul_le_mul_of_nonneg_right (show 2*C ≤ w by linarith only [hc',hw']) hv'.le
    have hm₃ := mul_le_mul_of_nonneg_right (show 1 ≤ A-1-C by linarith only [hc'])
      (mul_pos hw₀ hv').le
    linarith only [hlarge,hm₁,hm₂,hm₃]
  · intro x hx
    have hle := mul_le_mul_of_nonneg_right hw (mul_pos hw₀ hv').le
    linarith only [hm x (hx.trans (by linarith only [hle])),
      mul_le_mul_of_nonneg_right hc hv'.le]

end
end FiniteRange.Games
