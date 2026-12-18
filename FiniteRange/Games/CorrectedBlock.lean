import FiniteRange.Games.TaggedResponse
import FiniteRange.Games.RetainedBlockPay

/-! O4. Pay the interruption charge and the conditional mean of the
clean shortfall as an additive correction to each actual block. -/

open scoped Classical
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A : Type*}

theorem flagPlanValue_add (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    (r s : A×Bool→ℝ) :
    tree.flagPlanValue f p q false (fun a => r a+s a)=
      tree.flagPlanValue f p q false r+tree.flagPlanValue f p q false s := by
  simp only [flagPlanValue,Bool.false_eq_true,↓reduceIte,planValue_add,cleanPlanValue_add]
  ring

theorem flagPlanValue_unflagged (tree : TurnTree A) (f r : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.flagPlanValue f p q false (fun a => r a.1)=tree.planValue r p q := by
  simp [flagPlanValue]

theorem flagPlanValue_interruption (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (c : ℝ) :
    tree.flagPlanValue f p q false (fun a => if a.2 then c else 0)=c*tree.interruptionProbability f p q := by
  simp only [flagPlanValue,if_true,if_false,Bool.false_eq_true,↓reduceIte,interruptionProbability]
  rw [planValue_const,tree.cleanPlanValue_const f p q 0,tree.cleanPlanValue_const f p q c]
  ring

theorem flagPlanValue_clean (tree : TurnTree A) (f r : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (c : ℝ) :
    tree.flagPlanValue f p q false (fun a => if a.2 then 0 else c*r a.1)=c*tree.cleanPlanValue f r p q := by
  simp only [flagPlanValue,if_true,if_false,Bool.false_eq_true,↓reduceIte]
  rw [planValue_const,tree.cleanPlanValue_const f p q 0,cleanPlanValue_mul]
  ring

def correctedBlock (f r s : A→ℝ) (v δ charge κ L η : ℝ) (a : A×Bool) : ℝ :=
  (f a.1+r a.1-v-δ-charge-L*η)+(if a.2 then κ else 0)+(if a.2 then 0 else L*s a.1)

theorem correctedBlock_response (tree : TurnTree A) (f r s : A→ℝ) {κ M η : ℝ}
    (hκ : 0<κ) (hgap : tree.separatedGaps f κ) (hf : tree.value f=0) (hr : ∀ a, |r a|≤M)
    (hs : ∀ a, 0≤s a) (hshort : (tree.orderedRetained f).cooperate s≤η)
    (v δ charge L : ℝ) (hL : 0≤L) (hv : (tree.orderedRetained f).value r≤v+δ+charge) :
    ∃ Q : MinTurnPlan tree, ∀ K : ℝ, K≤κ-2*M →
      (tree.responseTree f Q false).value (correctedBlock f r s v δ charge K L η)≤0 := by
  obtain ⟨Q,hQ⟩ := tree.retained_min_block f r hκ hgap hr
  refine ⟨Q,fun K hK => ?_⟩
  obtain ⟨p,hp⟩ := tree.responseTree_attained f Q false (correctedBlock f r s v δ charge K L η)
  rw [hp]
  unfold correctedBlock
  rw [flagPlanValue_add,flagPlanValue_add,tree.flagPlanValue_unflagged f (fun a => f a+r a-v-δ-charge-L*η) p Q,flagPlanValue_interruption,flagPlanValue_clean]
  have he : (fun a => f a+r a-v-δ-charge-L*η)=fun a => f a+r a+(-v-δ-charge-L*η) := by funext a; ring
  rw [he,tree.planValue_add,tree.planValue_const]
  obtain ⟨hpay,hclean⟩ := hQ p
  have hslow := (hclean s hs).trans hshort
  have hI := tree.interruptionProbability_nonneg f p Q
  have hpenalty := mul_le_mul_of_nonneg_right hK hI
  have hshort' := mul_le_mul_of_nonneg_left hslow hL
  rw [hf,zero_add] at hpay
  linarith only [hpay,hv,hpenalty,hshort']

end TurnTree
end
end FiniteRange.Games
