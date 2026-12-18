import Mathlib.Tactic

/-! O4: the expected interruption accounting once the record-mark
and slow-block estimates are imposed. The discarded tilt losses
absorb the expected costs of interruptions. -/

namespace FiniteRange.Games

theorem interruption_budget {n l ε C C₂ θ η κ B I J Z : ℝ}
    (hl : 0≤l) (hε : 0≤ε) (hC : 0≤C) (hC₂ : 0≤C₂) (hB : 0≤B) (hI : 0≤I)
    (hsmall : C*θ+C*C₂*η≤ε/4)
    (hpenalty : ε*l/2+C*l*(C₂+1)≤κ)
    (hblocks : l*B≤n+l*(I+1)) (hslow : J≤η*B)
    (hmark : Z≤θ*B+C₂*(I+J+1)) :
    ε*l*B/4+C*l*(Z+I+1)-κ*I≤ε*n/2+(ε*l/2+C*l*(C₂+1)) := by
  have h₁ := mul_le_mul_of_nonneg_left hslow hC₂
  have h₂ := mul_le_mul_of_nonneg_left hmark (mul_nonneg hC hl)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hC hl)
  have h₄ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hl hB)
  have h₅ := mul_le_mul_of_nonneg_left hblocks (show 0≤ε/2 by linarith)
  have h₆ := mul_le_mul_of_nonneg_right hpenalty hI
  nlinarith only [h₂,h₃,h₄,h₅,h₆]

end FiniteRange.Games
