import FiniteRange.Shared.Support

/-! HJ G6 and Games H9. Uniform one-sided Taylor estimate at a support
point. Compact strict convexity is used only in the midpoint margin. -/
open Set Metric
open scoped RealInnerProductSpace
namespace FiniteRange.Shared
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {P M ε : ℝ}

theorem support_error (h : IsCompact K) (hc : StrictConvex ℝ K) (hP : 0 < P)
    (hb : ∀ x ∈ K, ‖x‖ ≤ P) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ z x : E, x ∈ K → supportValue K z = ⟪x,z⟫ →
      ∀ v : E, ‖v‖ ≤ η*‖z‖ →
        supportValue K (z+v) ≤ supportValue K z + ⟪x,v⟫ + ε*‖v‖ := by
  obtain ⟨δ,hd,hm⟩ := midpoint_margin h hc he
  refine ⟨δ/P,by positivity,?_⟩
  intro z x hx hmax v hv
  obtain ⟨y,hy,hval⟩ := support_attained h ⟨x,hx⟩ (z+v)
  have hz := inner_le_support h hy z
  have ht := real_inner_le_norm (y-x) v
  rw [inner_sub_left] at ht
  rw [hval,inner_add_right]
  rcases le_total ‖y-x‖ ε with hnear | hfar
  · linarith only [hz,ht,mul_le_mul_of_nonneg_right hnear (norm_nonneg v)]
  have hl := support_lower h (hm y hy x hx hfar) hd z
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at hl
  have hd' : ‖y-x‖ ≤ 2*P := by linarith [norm_sub_le y x,hb x hx,hb y hy]
  have hv' := mul_le_mul_of_nonneg_left hv hP.le
  rw [← mul_assoc,mul_div_cancel₀ _ hP.ne'] at hv'
  linarith only [hmax,hl,ht,mul_le_mul_of_nonneg_right hd' (norm_nonneg v),
    hv',mul_nonneg he.le (norm_nonneg v)]

theorem support_step_size (h : IsCompact K) (hc : StrictConvex ℝ K) (hP : 0 < P)
    (hb : ∀ x ∈ K, ‖x‖ ≤ P) (hM : 0 < M) (he : 0 < ε) {B σ : ℝ}
    (hB : 0 < B) (hσ : 0 < σ) :
    ∃ τ : ℝ, 0 < τ ∧ B*τ < σ ∧ ∀ z x : E, x ∈ K → supportValue K z = ⟪x,z⟫ →
      ∀ v : E, ‖v‖ ≤ M*(τ*‖z‖) →
        supportValue K (z+v) ≤ supportValue K z + ⟪x,v⟫ + ε*(τ*‖z‖) := by
  obtain ⟨η,hη,het⟩ := support_error h hc hP hb (div_pos he hM)
  let τ := min (σ/B/2) (η/M)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ₁ : B*τ < σ := by
    rw [mul_comm,← lt_div_iff₀ hB]
    exact (min_le_left _ _).trans_lt (half_lt_self (div_pos hσ hB))
  have hτ₂ : M*τ ≤ η := (le_div_iff₀' hM).mp (min_le_right _ _)
  refine ⟨τ,hτ,hτ₁,?_⟩
  intro z x hx hmax v hv
  have hv' : ‖v‖ ≤ η*‖z‖ := hv.trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hτ₂ (norm_nonneg z))
  refine (het z x hx hmax v hv').trans (add_le_add_right ?_ _)
  have ht := mul_le_mul_of_nonneg_left hv (div_pos he hM).le
  rwa [← mul_assoc,div_mul_cancel₀ _ hM.ne'] at ht

end FiniteRange.Shared
