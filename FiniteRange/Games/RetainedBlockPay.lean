import FiniteRange.Games.RetainedCoupling
import FiniteRange.Games.CleanPenalty

/-! O4: one fixed block plan follows the retained minimizing plan,
compensating the cost of an interruption by its pure-tilt loss. The
expected slow-block indicator on clean paths is bounded by that of the
hypothetical retained completion. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

theorem planValue_add (tree : TurnTree A) (f g : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.planValue (fun l => f l+g l) p q=tree.planValue f p q+tree.planValue g p q := by
  induction tree with
  | leaf l => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q => exact ih i p (q i)
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q => exact ih i (p i) q
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q => simp only [planValue,ih,mul_add,Finset.sum_add_distrib]

theorem retained_min_block (tree : TurnTree A) (f r : A→ℝ) {κ M : ℝ} (hκ : 0<κ)
    (hgap : tree.separatedGaps f κ) (hpay : ∀ l, |r l|≤M) :
    ∃ Q : MinTurnPlan tree, ∀ p : MaxTurnPlan tree,
      tree.planValue (fun l => f l+r l) p Q≤tree.value f+(tree.orderedRetained f).value r+
        (2*M-κ)*tree.interruptionProbability f p Q ∧
      (∀ s : A→ℝ, (∀ l, 0≤s l) → tree.cleanPlanValue f s p Q≤(tree.orderedRetained f).cooperate s) := by
  let T := tree.orderedRetained f
  let q := T.minPlan r
  obtain ⟨Q,hQ⟩ := tree.retained_min_lift f q
  refine ⟨Q,fun p => ?_⟩
  obtain ⟨P,hcharge,hmono⟩ := hQ p
  have hpure := tree.interruption_pure_payment f hκ hgap p Q hcharge
  have hactual := (abs_le.mp (tree.plan_minus_clean_bound f r p Q hpay)).2
  have h₁ := hmono (fun _=>-M) r (fun a => (abs_le.mp (hpay a)).1)
  rw [T.planValue_const,tree.cleanPlanValue_const] at h₁
  have hδ : tree.cleanPlanValue f r p Q≤T.planValue r P q+M*tree.interruptionProbability f p Q := by
    unfold interruptionProbability
    linarith only [h₁]
  have hres := T.minPlan_guarantee r P
  refine ⟨?_,fun s hs => ?_⟩
  · rw [tree.planValue_add]
    change T.planValue r P q≤T.value r at hres
    linarith only [hpure,hactual,hδ,hres]
  · have h₀ := hmono (fun _=>0) s hs
    rw [T.planValue_const,tree.cleanPlanValue_const,zero_mul,sub_zero] at h₀
    have h := T.planValue_le_cooperate s P q
    linarith only [h₀,h]

end TurnTree
end
end FiniteRange.Games
