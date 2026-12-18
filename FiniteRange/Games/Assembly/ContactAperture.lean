import FiniteRange.Games.Assembly.ContactScales

/-! The change of aperture between consecutive radii pays the full
penalty for the displaced minimum in the discrete contact argument. -/
namespace FiniteRange.Games
noncomputable section

def aperture (u : ℝ) (i : ℕ) := u*(1+1/((i:ℝ)+1))

theorem aperture_bounds {u : ℝ} (hu : 0 ≤ u) (i : ℕ) :
    u ≤ aperture u i ∧ aperture u i ≤ 2*u := by
  have h : (1:ℝ)/((i:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold aperture
  have hp : 0 ≤ (1:ℝ)/((i:ℝ)+1) := by positivity
  constructor <;> nlinarith

theorem aperture_succ (u : ℝ) (i : ℕ) :
    aperture u i-aperture u (i+1) = u/(((i:ℝ)+1)*(i+2)) := by
  unfold aperture
  rw [Nat.cast_succ,add_assoc (i:ℝ),one_add_one_eq_two]
  field_simp
  ring

theorem aperture_step {u r R : ℝ} (hu : 0 < u) (hu' : u < 1/4)
    (i : ℕ) (hr : 0 < r) (hR : R = (contactFactor i:ℝ)*r) :
    aperture u (i+1) ≤ aperture u i ∧ 9 ≤ (contactFactor i:ℝ) ∧
    r+u*R < R ∧ 10*aperture u i*r < (aperture u i-aperture u (i+1))*(R-r) := by
  have hf : (9:ℝ) ≤ contactFactor i := by unfold contactFactor; push_cast; nlinarith
  have hs : 9*r ≤ R := by rw [hR]; exact mul_le_mul_of_nonneg_right hf hr.le
  have hp : 0 < R := by linarith
  have hd : 0 < aperture u i-aperture u (i+1) := by rw [aperture_succ]; positivity
  have hprod : (aperture u i-aperture u (i+1))*R = 64*u*r := by
    rw [aperture_succ,hR]
    unfold contactFactor
    push_cast
    field_simp
  refine ⟨(sub_pos.mp hd).le,hf,by nlinarith,?_⟩
  have h := (aperture_bounds hu.le i).2
  have h' := mul_le_mul_of_nonneg_right h hr.le
  nlinarith [mul_pos hu hr,mul_le_mul_of_nonneg_left hs hd.le]

end
end FiniteRange.Games
