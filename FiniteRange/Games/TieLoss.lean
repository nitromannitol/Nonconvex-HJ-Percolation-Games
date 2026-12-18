import FiniteRange.Games.TreeCooperation

/-! O4: pure-tilt payments telescope through all observed choices and
public chance branches. Discarded choices contribute their signed
parent-to-child losses, with the exact probability weight of the
branch under the two contingent plans. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

def maxDecisionCharge (f : A→ℝ) (charge : ℝ→ℝ) : (tree : TurnTree A) → MaxTurnPlan tree → MinTurnPlan tree → ℝ
  | .leaf _,_,_ => 0
  | .maxChoice n child,.maxChoice i p,.maxChoice q =>
    charge (value f (.maxChoice n child)-value f (child i))+maxDecisionCharge f charge (child i) p (q i)
  | .minChoice _ child,.minChoice p,.minChoice i q => maxDecisionCharge f charge (child i) (p i) q
  | .chance _ w _ _ child,.chance p,.chance q => ∑ i,w i*maxDecisionCharge f charge (child i) (p i) (q i)

def minDecisionCharge (f : A→ℝ) (charge : ℝ→ℝ) : (tree : TurnTree A) → MaxTurnPlan tree → MinTurnPlan tree → ℝ
  | .leaf _,_,_ => 0
  | .maxChoice _ child,.maxChoice i p,.maxChoice q => minDecisionCharge f charge (child i) p (q i)
  | .minChoice n child,.minChoice p,.minChoice i q =>
    charge (value f (child i)-value f (.minChoice n child))+minDecisionCharge f charge (child i) (p i) q
  | .chance _ w _ _ child,.chance p,.chance q => ∑ i,w i*minDecisionCharge f charge (child i) (p i) (q i)

/-- The conditional chance averages leave no net pure-tilt loss. -/
theorem planValue_charges (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    tree.planValue f p q-tree.value f=tree.minDecisionCharge f id p q-tree.maxDecisionCharge f id p q := by
  induction tree with
  | leaf a => cases p; cases q; simp [planValue,value,maxDecisionCharge,minDecisionCharge]
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [planValue,maxDecisionCharge,minDecisionCharge,id_eq]
    linarith only [ih i p (q i)]
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [planValue,maxDecisionCharge,minDecisionCharge,id_eq]
    linarith only [ih i (p i) q]
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [planValue,value,maxDecisionCharge,minDecisionCharge]
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub,← mul_sub,ih i (p i) (q i)]

theorem maxCharge_nonnegative (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    0≤tree.maxDecisionCharge f id p q := by
  induction tree with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    simp only [maxDecisionCharge,id_eq]
    exact add_nonneg (sub_nonneg.mpr (le_finiteMax (fun j => (child j).value f) i)) (ih i p (q i))
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (p i) q
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ih i (p i) (q i))

theorem minCharge_nonnegative (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    0≤tree.minDecisionCharge f id p q := by
  induction tree with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i p (q i)
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    simp only [minDecisionCharge,id_eq]
    exact add_nonneg (sub_nonneg.mpr (finiteMin_le (fun j => (child j).value f) i)) (ih i (p i) q)
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ih i (p i) (q i))

/-- Choosing a pure optimal continuation at every decision of Min
eliminates Min's total pure-tilt charge, whatever Max's choices. -/
theorem minPlan_charge_zero (tree : TurnTree A) (f : A→ℝ) (p : MaxTurnPlan tree) :
    tree.minDecisionCharge f id p (tree.minPlan f)=0 := by
  induction tree with
  | leaf a => cases p; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    exact ih i p
  | minChoice n child ih =>
    cases p with | minChoice p =>
    let i := argmin (fun j => (child j).value f)
    change (child i).value f-finiteMin (fun j => (child j).value f)+
      (child i).minDecisionCharge f id (p i) ((child i).minPlan f)=0
    rw [ih i (p i)]
    simp [i,finiteMin]
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    simp [minDecisionCharge,minPlan,ih]

theorem maxPlan_charge_zero (tree : TurnTree A) (f : A→ℝ) (q : MinTurnPlan tree) :
    tree.maxDecisionCharge f id (tree.maxPlan f) q=0 := by
  induction tree with
  | leaf a => cases q; rfl
  | maxChoice n child ih =>
    cases q with | maxChoice q =>
    let i := argmax (fun j => (child j).value f)
    change finiteMax (fun j => (child j).value f)-(child i).value f+
      (child i).maxDecisionCharge f id ((child i).maxPlan f) (q i)=0
    rw [ih i (q i)]
    simp [i,finiteMax]
  | minChoice n child ih =>
    cases q with | minChoice i q =>
    exact ih i q
  | chance n w hw mass child ih =>
    cases q with | chance q =>
    simp [maxDecisionCharge,maxPlan,ih]

end TurnTree
end
end FiniteRange.Games
