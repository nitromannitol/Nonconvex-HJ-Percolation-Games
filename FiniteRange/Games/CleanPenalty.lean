import FiniteRange.Games.CleanPlan

/-! O4: the actual probability of a discarded decision is bounded by
the expected count of such decisions. The pure tilt losses therefore
pay for the actual interruption probability. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

theorem discardedCharge_nonneg (x : ℝ) : 0≤discardedCharge x := by unfold discardedCharge; split <;> norm_num

theorem maxDiscarded_nonneg (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    0≤tree.maxDecisionCharge f discardedCharge p q := by
  induction tree with
  | leaf l => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact add_nonneg (discardedCharge_nonneg _) (ih i p (q i))
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q => exact ih i (p i) q
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q => exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ih i (p i) (q i))

theorem minDiscarded_nonneg (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    0≤tree.minDecisionCharge f discardedCharge p q := by
  induction tree with
  | leaf l => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q => exact ih i p (q i)
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q => exact add_nonneg (discardedCharge_nonneg _) (ih i (p i) q)
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q => exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ih i (p i) (q i))

theorem interruption_le_discarded (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.interruptionProbability f p q≤tree.maxDecisionCharge f discardedCharge p q+tree.minDecisionCharge f discardedCharge p q := by
  induction tree with
  | leaf l => cases p; cases q; simp [interruptionProbability,cleanPlanValue,maxDecisionCharge,minDecisionCharge]
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [interruptionProbability,cleanPlanValue,maxDecisionCharge,minDecisionCharge]
    by_cases h : (child i).value f=value f (.maxChoice n child)
    · rw [if_pos h,show value f (.maxChoice n child)-value f (child i)=0 by rw [h,sub_self]]
      simpa [discardedCharge,interruptionProbability] using ih i p (q i)
    · rw [if_neg h]
      have hle : (child i).value f≤value f (.maxChoice n child) := le_finiteMax (fun j => (child j).value f) i
      have hpos := sub_pos.mpr (lt_of_le_of_ne hle h)
      simp only [discardedCharge,if_pos hpos,sub_zero]
      linarith only [(child i).maxDiscarded_nonneg f p (q i),(child i).minDiscarded_nonneg f p (q i)]
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [interruptionProbability,cleanPlanValue,maxDecisionCharge,minDecisionCharge]
    by_cases h : (child i).value f=value f (.minChoice n child)
    · rw [if_pos h,show value f (child i)-value f (.minChoice n child)=0 by rw [h,sub_self]]
      simpa [discardedCharge,interruptionProbability] using ih i (p i) q
    · rw [if_neg h]
      have hle : value f (.minChoice n child)≤(child i).value f := finiteMin_le _ i
      have hpos := sub_pos.mpr (lt_of_le_of_ne hle (fun he => h he.symm))
      simp only [discardedCharge,if_pos hpos,sub_zero]
      linarith only [(child i).maxDiscarded_nonneg f (p i) q,(child i).minDiscarded_nonneg f (p i) q]
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [interruptionProbability,cleanPlanValue,maxDecisionCharge,minDecisionCharge] at *
    have he : (1-∑ i,w i*cleanPlanValue f (fun _=>1) (child i) (p i) (q i))=
        ∑ i,w i*(1-cleanPlanValue f (fun _=>1) (child i) (p i) (q i)) := by
      simp_rw [mul_sub,mul_one]
      rw [Finset.sum_sub_distrib,mass]
    rw [he,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ih i (p i) (q i)) (hw i)

theorem interruption_pure_payment (tree : TurnTree A) (f : A→ℝ) {κ : ℝ} (hκ : 0<κ)
    (hgap : tree.separatedGaps f κ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    (hmin : tree.minDecisionCharge f id p q=0) :
    tree.planValue f p q≤tree.value f-κ*tree.interruptionProbability f p q := by
  have hmin' := tree.minDecisionPenalty f hgap p q
  rw [hmin] at hmin'
  have h0 : tree.minDecisionCharge f discardedCharge p q=0 := by
    have h := tree.minDiscarded_nonneg f p q
    exact le_antisymm (nonpos_of_mul_nonpos_right hmin' hκ) h
  have h := tree.interruption_le_discarded f p q
  rw [h0,add_zero] at h
  exact (tree.max_interruption_payment f hgap p q hmin).trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h hκ.le) _)

end TurnTree
end
end FiniteRange.Games
