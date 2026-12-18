import FiniteRange.Games.Assembly.LineDiscountTransfer
import FiniteRange.Games.VisitReflection

/-! S2/L1. Expected visits bound the actual unnormalized resolvent
difference, uniformly over every positive resolvent parameter. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section
namespace Game
variable {I J X : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [DecidableEq X]
variable (G : Game X I J)

theorem resolvent_steer_min_of_visit (rule : Rule) {δ M C : ℝ}
    (hδ : 0<δ) (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    {x y : X} (hvisit : G.MinVisitBound rule x y C) :
    G.resolvent rule δ x-G.resolvent rule δ y≤2*M*C := by
  let r := δ/(1+δ)
  have hr : 0<r := by dsimp [r]; positivity
  have hr₁ : r≤1 := (div_le_iff₀ (by positivity : 0<1+δ)).mpr (by linarith)
  have hrδ : r≤δ := by
    apply (div_le_iff₀ (by positivity : 0<1+δ)).mpr
    nlinarith [sq_nonneg δ]
  have hC : 0≤C := by simpa using hvisit 0
  have hg := G.discount_steer_min_of_visit rule hr hr₁ hM hpay x y C hvisit
  unfold resolvent
  rw [← sub_div,div_le_iff₀ hδ]
  exact hg.trans (by
    have h := mul_le_mul_of_nonneg_right hrδ (mul_nonneg (by positivity : 0≤2*M) hC)
    dsimp [r] at h
    dsimp [r] at hg
    nlinarith only [h])

omit [DecidableEq X] in
theorem discount_reflection (rule : Rule) {r M : ℝ} (hr : 0<r) (hr₁ : r≤1) (hM : 0≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (x : X) :
    G.reflect.discountValue rule.reflect r x= -(G.discountValue rule r x) := by
  have hpay' (x : X) (j : J) (i : I) : |G.reflect.reward x j i|≤M := by
    simpa only [reflect,abs_neg] using hpay x i j
  have h₁ := G.reflect.discount_tendsto rule.reflect hr hr₁ hM hpay' x
  have h₂ := (G.discount_tendsto rule hr hr₁ hM hpay x).neg
  apply tendsto_nhds_unique h₁
  simpa only [discountTrunc,evaluation_reflect] using h₂

theorem resolvent_steer_max_of_visit (rule : Rule) {δ M C : ℝ}
    (hδ : 0<δ) (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    {x y : X} (hvisit : G.reflect.MinVisitBound rule.reflect x y C) :
    G.resolvent rule δ y-G.resolvent rule δ x≤2*M*C := by
  have hpay' (x : X) (j : J) (i : I) : |G.reflect.reward x j i|≤M := by
    simpa only [reflect,abs_neg] using hpay x i j
  have hh := G.reflect.resolvent_steer_min_of_visit rule.reflect hδ hM hpay' hvisit
  have hr : 0<δ/(1+δ) := by positivity
  have hr₁ : δ/(1+δ)≤1 := (div_le_iff₀ (by positivity : 0<1+δ)).mpr (by linarith)
  unfold resolvent at hh ⊢
  rw [G.discount_reflection rule hr hr₁ hM hpay x,
    G.discount_reflection rule hr hr₁ hM hpay y,neg_div,neg_div] at hh
  linarith

end Game
end
end FiniteRange.Games
