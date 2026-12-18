import FiniteRange.Shared.LowSlope
import FiniteRange.Shared.Rings

/-! A fixed scaled mesh on each HJ annulus. The net center can move by one
unit, and both the evaluation time and the evaluation position move. -/
open Filter MeasureTheory Set Metric Real
namespace FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω} {a b α J ε C R : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def shell (d : ℕ) (J : ℝ) := {z : EuclideanSpace ℝ (Fin d) | 1/J ≤ ‖z‖ ∧ ‖z‖ ≤ J}

theorem compact_shell (d : ℕ) (J : ℝ) : IsCompact (shell d J) := by
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) J).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  intro z hz
  simpa [mem_closedBall] using hz.2

theorem mesh_exists (hα : 0 < α) (hJ : 0 < J) (hC : 0 ≤ C) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/J ∧ C*(2+α)*ε ≤ (b-a)*(α/J) := by
  have hg := sub_pos.mpr hab
  let e := (b-a)*(α/J) / (C*(2+α)+1)
  have he : 0 < e := by unfold e; positivity
  refine ⟨min (1/J) e,lt_min (by positivity) he,min_le_left _ _,?_⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
  have hh : (C*(2+α)+1)*e = (b-a)*(α/J) := mul_div_cancel₀ _ (by positivity)
  linarith

theorem mesh_compare (hα : 0 < α) (hJ : 0 < J) (hC : 0 ≤ C)
    (hε : 0 < ε) (he : ε ≤ 1/J) (he' : C*(2+α)*ε ≤ (b-a)*(α/J))
    (hR : 1/ε ≤ R) (hab : a < b)
    (f : ℝ → V → ℝ)
    (hm : ∀ t > 0, ∀ u ∈ Icc t (2*t), ∀ x y,
      |f u x - f t y| ≤ C * (dist x y + u - t) / t)
    {x y z w : V} (hxy : dist x y ≤ 1) (hz : z ∈ shell d J) (hw : w ∈ shell d J)
    (hzw : dist z w ≤ ε) :
    |f (α*‖R • z‖) (x+R • z) - f (α*‖R • w‖) (y+R • w)| ≤ b-a := by
  have hr := (div_pos one_pos hε).trans_le hR
  have h1 := (div_le_iff₀ hε).mp hR
  have hd : dist (x+R • z) (y+R • w) ≤ 2*(R*ε) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀,Real.norm_of_nonneg hr.le]
    linarith [mul_le_mul_of_nonneg_left hzw hr.le]
  let t := α*‖R • z‖
  let u := α*‖R • w‖
  have ht : (α/J)*R ≤ t := by
    unfold t
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    linarith only [mul_le_mul_of_nonneg_left hz.1 (mul_pos hα hr).le,
      show α * R * (1/J) = α/J*R by ring]
  have hu : (α/J)*R ≤ u := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    linarith only [mul_le_mul_of_nonneg_left hw.1 (mul_pos hα hr).le,
      show α * R * (1/J) = α/J*R by ring]
  have heR : α*R*ε ≤ α/J*R := by
    linarith only [mul_le_mul_of_nonneg_left he (mul_pos hα hr).le,
      show α * R * (1/J) = α/J*R by ring]
  have htu : |t-u| ≤ α*R*ε := by
    unfold t u
    rw [← mul_sub,abs_mul,abs_of_pos hα,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hα.le
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← dist_eq_norm,dist_smul₀,Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hzw hr.le
  have aux (s v : ℝ) (x' y' : V) (hs : α/J*R ≤ s) (hv : s ≤ v)
      (hvs : v-s ≤ α*R*ε) (hxy' : dist x' y' ≤ 2*(R*ε)) :
      |f v x' - f s y'| ≤ b-a := by
    have hs0 := (mul_pos (div_pos hα hJ) hr).trans_le hs
    refine (hm s hs0 v ⟨hv,by linarith⟩ x' y').trans ((div_le_iff₀ hs0).mpr ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab.le))
    linarith only [mul_le_mul_of_nonneg_right he' hr.le,
      mul_le_mul_of_nonneg_left hxy' hC, mul_le_mul_of_nonneg_left hvs hC]
  rcases le_total u t with h | h
  · exact aux u t _ _ hu h (abs_le.mp htu).2 hd
  rw [abs_sub_comm]
  exact aux t u _ _ ht h (by linarith [(abs_le.mp htu).1]) (by rwa [dist_comm])

end FiniteRange.Shared
