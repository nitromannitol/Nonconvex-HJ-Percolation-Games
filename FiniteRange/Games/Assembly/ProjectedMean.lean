import FiniteRange.Games.Assembly.Translate
import FiniteRange.Games.RayObservation

/-! Estimates on the actual additive subgroup. The slope norm is
computed in the span, independently of the embedding used for nets. -/
open MeasureTheory
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem projected_bound (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p q : E) (x y : X) :
    |projectedPotential pos q x-projectedPotential pos p x-
      (projectedPotential pos q y-projectedPotential pos p y)| ≤ ‖q-p‖*dist x y := by
  rw [hdist]
  simpa only [inner_sub_right,inner_sub_left,projectedPotential,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk] using abs_real_inner_le_norm (q-p) (pos x-pos y)

namespace TranslateModel
variable [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def pureSymbol (p : X →+ ℝ) := matrixValue m.rule (fun i j => -p (m.moves i j))

theorem symbol_bound (p : X →+ ℝ) {M : ℝ} {ω : Ω}
    (h : ∀ x i j, |m.g ω x i j| ≤ M) {n : ℕ} (hn : 0 < n) (x : X) :
    |m.mean p n x ω - m.pureSymbol p| ≤ M := by
  let H := latticeGame m.moves (fun _ i j => -p (m.moves i j))
  have he : H.average m.rule n x = m.pureSymbol p := by
    unfold Game.average Game.total
    rw [H.constantReward_evaluation m.rule 1 1 zero_le_one
      (fun i j => -p (m.moves i j)) (fun _ _ _ => rfl),weightMass_one,one_mul]
    unfold pureSymbol
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [← he]
  apply ((m.game ω).tilt p).average_perturbation H m.rule (fun _ _ _ => rfl) _ hn x
  intro y i j
  rw [game,latticeGame_tilt_reward]
  change |m.g ω y i j-p (m.moves i j)- -p (m.moves i j)| ≤ M
  rw [show m.g ω y i j-p (m.moves i j)- -p (m.moves i j) = m.g ω y i j by ring]
  exact h y i j

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem slope_increment (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p q : E) (i : I) (j : J) :
    |projectedPotential pos p (m.moves i j)-projectedPotential pos q (m.moves i j)| ≤
      m.D*dist p q := by
  have h := projected_bound pos hdist q p (m.moves i j) 0
  simp only [map_zero,sub_zero] at h
  have hx := m.jump 0 i j
  rw [zero_add] at hx
  rw [dist_eq_norm,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem projected_payoff (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p : E) {M : ℝ} {ω : Ω} (h : ∀ x i j, |m.g ω x i j| ≤ M) (x : X) (i : I) (j : J) :
    |((m.game ω).tilt (projectedPotential pos p)).reward x i j| ≤ M+m.D*‖p‖ := by
  rw [game,latticeGame_tilt_reward]
  refine (abs_sub _ _).trans (add_le_add (h x i j) ?_)
  have hz : projectedPotential pos (0:E) (m.moves i j) = 0 := inner_zero_left _
  simpa only [hz,sub_zero,dist_zero_right] using m.slope_increment pos hdist p 0 i j

theorem mean_lip (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p q : E) {n : ℕ} (hn : 0 < n) (x : X) (ω : Ω) :
    |m.mean (projectedPotential pos p) n x ω - m.mean (projectedPotential pos q) n x ω|
      ≤ m.D*dist p q := by
  apply ((m.game ω).tilt (projectedPotential pos p)).average_perturbation
    ((m.game ω).tilt (projectedPotential pos q)) m.rule (fun _ _ _ => rfl) _ hn x
  intro y i j
  rw [game,latticeGame_tilt_reward,latticeGame_tilt_reward,sub_sub_sub_cancel_left,abs_sub_comm]
  exact m.slope_increment pos hdist p q i j

end TranslateModel
end
end FiniteRange.Games
