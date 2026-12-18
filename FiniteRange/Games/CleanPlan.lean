import FiniteRange.Games.TiePenalty

/-! O4: the contribution of paths with no discarded decision, expressed
as the actual finite conditional expectation with a zero mask after
any nonoptimal pure-tilt choice. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

def cleanPlanValue (f r : A→ℝ) : (tree : TurnTree A) → MaxTurnPlan tree → MinTurnPlan tree → ℝ
  | .leaf l,_,_ => r l
  | .maxChoice n child,.maxChoice i p,.maxChoice q =>
    if (child i).value f=value f (.maxChoice n child) then cleanPlanValue f r (child i) p (q i) else 0
  | .minChoice n child,.minChoice p,.minChoice i q =>
    if (child i).value f=value f (.minChoice n child) then cleanPlanValue f r (child i) (p i) q else 0
  | .chance _ w _ _ child,.chance p,.chance q => ∑ i,w i*cleanPlanValue f r (child i) (p i) (q i)

theorem planValue_const (tree : TurnTree A) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (c : ℝ) :
    tree.planValue (fun _=>c) p q=c := by simpa using tree.planValue_affine p q (fun _=>0) 0 c

theorem cleanPlanValue_const (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (c : ℝ) :
    tree.cleanPlanValue f (fun _=>c) p q=c*tree.cleanPlanValue f (fun _=>1) p q := by
  induction tree with
  | leaf l => cases p; cases q; simp [cleanPlanValue]
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [cleanPlanValue]
    split <;> simp [ih]
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [cleanPlanValue]
    split <;> simp [ih]
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [cleanPlanValue,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem cleanPlanValue_mono (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    {r s : A→ℝ} (hrs : ∀ l, r l≤s l) : tree.cleanPlanValue f r p q≤tree.cleanPlanValue f s p q := by
  induction tree with
  | leaf l => cases p; cases q; exact hrs l
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [cleanPlanValue]
    split
    · exact ih i p (q i)
    · rfl
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [cleanPlanValue]
    split
    · exact ih i (p i) q
    · rfl
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (p i) (q i)) (hw i)

theorem plan_minus_clean_mono (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    {r s : A→ℝ} (hrs : ∀ l, r l≤s l) :
    tree.planValue r p q-tree.cleanPlanValue f r p q≤tree.planValue s p q-tree.cleanPlanValue f s p q := by
  induction tree with
  | leaf l => cases p; cases q; simp [planValue,cleanPlanValue]
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [planValue,cleanPlanValue]
    split
    · exact ih i p (q i)
    · simpa using (child i).planValue_mono p (q i) hrs
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [planValue,cleanPlanValue]
    split
    · exact ih i (p i) q
    · simpa using (child i).planValue_mono (p i) q hrs
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [planValue,cleanPlanValue,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (ih i (p i) (q i)) (hw i)

def interruptionProbability (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) : ℝ :=
  1-tree.cleanPlanValue f (fun _=>1) p q

theorem interruptionProbability_nonneg (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    0≤tree.interruptionProbability f p q := by
  have h := tree.plan_minus_clean_mono f p q (r := fun _=>0) (s := fun _=>1) (fun _ => zero_le_one)
  rw [tree.planValue_const p q 0,tree.planValue_const p q 1,tree.cleanPlanValue_const f p q 0,zero_mul,sub_zero] at h
  exact h

theorem interruptionProbability_le_one (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.interruptionProbability f p q≤1 := by
  have h := tree.cleanPlanValue_mono f p q (r := fun _=>0) (s := fun _=>1) (fun _=>zero_le_one)
  rw [tree.cleanPlanValue_const f p q 0,zero_mul] at h
  exact sub_le_self _ h

theorem plan_minus_clean_bound (tree : TurnTree A) (f r : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    {M : ℝ} (hb : ∀ l, |r l|≤M) :
    |tree.planValue r p q-tree.cleanPlanValue f r p q|≤M*tree.interruptionProbability f p q := by
  have h₁ := tree.plan_minus_clean_mono f p q (r := fun _=> -M) (s := r) (fun l => (abs_le.mp (hb l)).1)
  have h₂ := tree.plan_minus_clean_mono f p q (r := r) (s := fun _=>M) (fun l => (abs_le.mp (hb l)).2)
  rw [tree.planValue_const,tree.cleanPlanValue_const] at h₁ h₂
  unfold interruptionProbability
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end TurnTree
end
end FiniteRange.Games
