import FiniteRange.Games.TreeCooperation
import Mathlib.Analysis.SpecialFunctions.Exp

/-! O1: strictly positive expected progress for every pair of
contingent turn plans implies a uniform exponential contraction of
the negative height increment, including the chance branches. -/

namespace FiniteRange.Games

noncomputable section

theorem real_exp_quadratic_upper (x : ℝ) (hx : |x|≤1) :
    Real.exp x≤1+x+x^2 := by
  have hc : ‖(x:ℂ)‖≤1 := by simpa [Complex.norm_real,Real.norm_eq_abs] using hx
  have h := Complex.exp_bound_sq 0 (x:ℂ) hc
  simp only [zero_add,Complex.exp_zero,smul_eq_mul,mul_one,norm_one,one_mul] at h
  have h' : |Real.exp x-1-x|≤x^2 := by
    have he : ((Real.exp x-1-x:ℝ):ℂ)=Complex.exp (x:ℂ)-1-(x:ℂ) := by
      simp only [Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_one]
    rw [← he,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
    exact h
  linarith [(abs_le.mp h').2]

namespace TurnTree

variable {L : Type*}

theorem positive_progress_mgf (tree : TurnTree L) (height : L → ℝ)
    {a B : ℝ} (ha : 0<a) (hB : 0<B) (hbound : ∀ l, |height l|≤B)
    (hgain : ∀ p : MaxTurnPlan tree, ∀ q : MinTurnPlan tree, a≤tree.planValue height p q) :
    ∃ t r : ℝ, 0<t∧0<r∧r<1∧tree.cooperate (fun l => Real.exp (-t*height l))≤r := by
  let t := min (1/B) (a/(2*B^2))
  have ht : 0<t := lt_min (by positivity) (by positivity)
  have htB : t*B≤1 := (le_div_iff₀ hB).mp (min_le_left _ _)
  have htA : t*B^2≤a/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*B^2)).mp (min_le_right (1/B) (a/(2*B^2)))
    linarith
  have hpt (l : L) : Real.exp (-t*height l)≤1+t^2*B^2-t*height l := by
    have habs : |-t*height l|≤1 := by
      rw [abs_mul,abs_neg,abs_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (hbound l) ht.le).trans htB
    have h := real_exp_quadratic_upper _ habs
    have hs := pow_le_pow_left₀ (abs_nonneg (height l)) (hbound l) 2
    rw [sq_abs] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]
  obtain ⟨p,q,he⟩ := tree.cooperate_attained (fun l => Real.exp (-t*height l))
  have h := tree.planValue_mono p q hpt
  have hlin : (fun l => 1+t^2*B^2-t*height l)=(fun l => (-t)*height l+(1+t^2*B^2)) := by funext l; ring
  rw [hlin,tree.planValue_affine,he] at h
  have hlt : tree.cooperate (fun l => Real.exp (-t*height l))<1 := by
    nlinarith [mul_le_mul_of_nonneg_left (hgain p q) ht.le,mul_le_mul_of_nonneg_left htA ht.le]
  let r := (1+max 0 (tree.cooperate (fun l => Real.exp (-t*height l))))/2
  have hmax : max 0 (tree.cooperate (fun l => Real.exp (-t*height l)))<1 := max_lt (by norm_num) hlt
  have hr : 0<r := by dsimp [r]; positivity
  have hr' : r<1 := by dsimp [r]; linarith
  exact ⟨t,r,ht,hr,hr',by dsimp [r]; linarith [le_max_right 0 (tree.cooperate (fun l => Real.exp (-t*height l)))]⟩

end TurnTree
end
end FiniteRange.Games
