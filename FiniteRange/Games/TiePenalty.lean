import FiniteRange.Games.TieLoss

/-! O4: if every discarded decision loses at least κ, the signed
expected pure-tilt loss pays κ times the expected number of discarded
choices. This is valid for arbitrary observed contingent plans. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A : Type*}

def separatedGaps (f : A→ℝ) (κ : ℝ) : TurnTree A→Prop
  | .leaf _ => True
  | .maxChoice n child => (∀ i, value f (.maxChoice n child)-value f (child i)=0 ∨
      κ≤value f (.maxChoice n child)-value f (child i)) ∧ ∀ i, separatedGaps f κ (child i)
  | .minChoice n child => (∀ i, value f (child i)-value f (.minChoice n child)=0 ∨
      κ≤value f (child i)-value f (.minChoice n child)) ∧ ∀ i, separatedGaps f κ (child i)
  | .chance _ _ _ _ child => ∀ i, separatedGaps f κ (child i)

def discardedCharge (x : ℝ) : ℝ := if 0<x then 1 else 0

theorem discardedCharge_le {x κ : ℝ} (hx : 0≤x) (hgap : x=0∨κ≤x) : κ*discardedCharge x≤x := by
  classical
  unfold discardedCharge
  split
  · rename_i hp
    rw [mul_one]
    rcases hgap with rfl|h
    · linarith
    · exact h
  · simpa using hx

theorem maxDecisionPenalty (tree : TurnTree A) (f : A→ℝ) {κ : ℝ}
    (hgap : tree.separatedGaps f κ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    κ*tree.maxDecisionCharge f discardedCharge p q≤tree.maxDecisionCharge f id p q := by
  induction tree with
  | leaf a => cases p; cases q; simp [maxDecisionCharge]
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    have hg := hgap.1 i
    have h := discardedCharge_le (sub_nonneg.mpr (le_finiteMax (fun j => (child j).value f) i)) hg
    have hh := ih i (hgap.2 i) p (q i)
    simp only [maxDecisionCharge,id_eq,mul_add]
    exact add_le_add h hh
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (hgap.2 i) (p i) q
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [maxDecisionCharge,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact (by rw [mul_left_comm] : κ*(w i*(child i).maxDecisionCharge f discardedCharge (p i) (q i))=
      w i*(κ*(child i).maxDecisionCharge f discardedCharge (p i) (q i))).le.trans
      (mul_le_mul_of_nonneg_left (ih i (hgap i) (p i) (q i)) (hw i))

theorem minDecisionPenalty (tree : TurnTree A) (f : A→ℝ) {κ : ℝ}
    (hgap : tree.separatedGaps f κ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) :
    κ*tree.minDecisionCharge f discardedCharge p q≤tree.minDecisionCharge f id p q := by
  induction tree with
  | leaf a => cases p; cases q; simp [minDecisionCharge]
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i (hgap.2 i) p (q i)
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    have hg := hgap.1 i
    have h := discardedCharge_le (sub_nonneg.mpr (finiteMin_le (fun j => (child j).value f) i)) hg
    have hh := ih i (hgap.2 i) (p i) q
    simp only [minDecisionCharge,id_eq,mul_add]
    exact add_le_add h hh
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [minDecisionCharge,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm κ (w i)]
    exact mul_le_mul_of_nonneg_left (ih i (hgap i) (p i) (q i)) (hw i)

theorem max_interruption_payment (tree : TurnTree A) (f : A→ℝ) {κ : ℝ}
    (hgap : tree.separatedGaps f κ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    (hmin : tree.minDecisionCharge f id p q=0) :
    tree.planValue f p q≤tree.value f-κ*tree.maxDecisionCharge f discardedCharge p q := by
  have h := tree.planValue_charges f p q
  rw [hmin,zero_sub] at h
  linarith only [h,tree.maxDecisionPenalty f hgap p q]

theorem min_interruption_payment (tree : TurnTree A) (f : A→ℝ) {κ : ℝ}
    (hgap : tree.separatedGaps f κ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    (hmax : tree.maxDecisionCharge f id p q=0) :
    tree.value f+κ*tree.minDecisionCharge f discardedCharge p q≤tree.planValue f p q := by
  have h := tree.planValue_charges f p q
  rw [hmax,sub_zero] at h
  linarith only [h,tree.minDecisionPenalty f hgap p q]

end TurnTree
end
end FiniteRange.Games
