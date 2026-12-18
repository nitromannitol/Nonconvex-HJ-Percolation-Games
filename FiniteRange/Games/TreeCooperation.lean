import FiniteRange.Games.TurnTree

/-! O1/O4: cooperating players maximize the same bounded leaf
functional. Its maximum is attained by actual contingent plans,
and bounds the difference of two ordinary antagonistic tree values. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {L : Type*}

def cooperate (f : L → ℝ) : TurnTree L → ℝ
  | .leaf a => f a
  | .maxChoice _ child => finiteMax (fun i => cooperate f (child i))
  | .minChoice _ child => finiteMax (fun i => cooperate f (child i))
  | .chance _ w _ _ child => ∑ i, w i*cooperate f (child i)

theorem planValue_mono (tree : TurnTree L) (max : MaxTurnPlan tree) (min : MinTurnPlan tree)
    {f g : L → ℝ} (h : ∀ a, f a≤g a) :
    tree.planValue f max min≤tree.planValue g max min := by
  induction tree with
  | leaf a => cases max; cases min; exact h a
  | maxChoice n child ih =>
    cases max with
    | maxChoice i plan =>
      cases min with
      | maxChoice other => exact ih i plan (other i)
  | minChoice n child ih =>
    cases max with
    | minChoice other =>
      cases min with
      | minChoice i plan => exact ih i (other i) plan
  | chance n w hw mass child ih =>
    cases max with
    | chance p =>
      cases min with
      | chance q => exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i (p i) (q i)) (hw i))

theorem planValue_affine (tree : TurnTree L) (max : MaxTurnPlan tree) (min : MinTurnPlan tree)
    (f : L → ℝ) (a b : ℝ) : tree.planValue (fun l => a*f l+b) max min=a*tree.planValue f max min+b := by
  induction tree with
  | leaf l => cases max; cases min; rfl
  | maxChoice n child ih =>
    cases max with
    | maxChoice i plan =>
      cases min with
      | maxChoice other => exact ih i plan (other i)
  | minChoice n child ih =>
    cases max with
    | minChoice other =>
      cases min with
      | minChoice i plan => exact ih i (other i) plan
  | chance n w hw mass child ih =>
    cases max with
    | chance p =>
      cases min with
      | chance q =>
        simp only [planValue,ih]
        calc
          _ = ∑ i, (a*(w i*(child i).planValue f (p i) (q i))+b*w i) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
          _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,mass,mul_one]

theorem cooperate_attained (tree : TurnTree L) (f : L → ℝ) :
    ∃ max : MaxTurnPlan tree, ∃ min : MinTurnPlan tree, tree.planValue f max min=tree.cooperate f := by
  induction tree with
  | leaf a => exact ⟨.leaf a,.leaf a,rfl⟩
  | maxChoice n child ih =>
    choose p q he using ih
    let i := argmax (fun i => (child i).cooperate f)
    refine ⟨.maxChoice i (p i),.maxChoice q,?_⟩
    exact he i
  | minChoice n child ih =>
    choose p q he using ih
    let i := argmax (fun i => (child i).cooperate f)
    refine ⟨.minChoice p,.minChoice i (q i),?_⟩
    exact he i
  | chance n w hw mass child ih =>
    choose p q he using ih
    exact ⟨.chance p,.chance q,by simp only [cooperate,planValue,he]⟩

theorem planValue_le_cooperate (tree : TurnTree L) (f : L → ℝ)
    (max : MaxTurnPlan tree) (min : MinTurnPlan tree) :
    tree.planValue f max min≤tree.cooperate f := by
  induction tree with
  | leaf a => cases max; cases min; rfl
  | maxChoice n child ih =>
    cases max with
    | maxChoice i plan =>
      cases min with
      | maxChoice other => exact (ih i plan (other i)).trans (le_finiteMax (fun i => (child i).cooperate f) i)
  | minChoice n child ih =>
    cases max with
    | minChoice other =>
      cases min with
      | minChoice i plan => exact (ih i (other i) plan).trans (le_finiteMax (fun i => (child i).cooperate f) i)
  | chance n w hw mass child ih =>
    cases max with
    | chance p =>
      cases min with
      | chance q => exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i (p i) (q i)) (hw i))

theorem cooperate_mono (tree : TurnTree L) {f g : L → ℝ} (h : ∀ l, f l≤g l) :
    tree.cooperate f≤tree.cooperate g := by
  obtain ⟨p,q,he⟩ := tree.cooperate_attained f
  rw [← he]
  exact (tree.planValue_mono p q h).trans (tree.planValue_le_cooperate g p q)

theorem cooperate_affine (tree : TurnTree L) (f : L → ℝ) (a b : ℝ) (ha : 0≤a) :
    tree.cooperate (fun l => a*f l+b)=a*tree.cooperate f+b := by
  apply le_antisymm
  · obtain ⟨p,q,he⟩ := tree.cooperate_attained (fun l => a*f l+b)
    rw [← he,tree.planValue_affine]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (tree.planValue_le_cooperate f p q) ha) _
  · obtain ⟨p,q,he⟩ := tree.cooperate_attained f
    rw [← he,← tree.planValue_affine]
    exact tree.planValue_le_cooperate _ p q

theorem cooperate_const (tree : TurnTree L) (c : ℝ) : tree.cooperate (fun _ => c)=c := by
  simpa using tree.cooperate_affine (fun _ => 0) 0 c le_rfl

theorem value_difference_le_cooperate (tree : TurnTree L) (f g b : L → ℝ)
    (h : ∀ l, f l-g l≤b l) :
    tree.value f-tree.value g≤tree.cooperate b := by
  induction tree with
  | leaf l => exact h l
  | maxChoice n child ih =>
    change finiteMax (fun i => (child i).value f)-finiteMax (fun i => (child i).value g)≤
      finiteMax (fun i => (child i).cooperate b)
    let i := argmax (fun i => (child i).value f)
    have h₁ : (child i).value g≤finiteMax (fun i => (child i).value g) := le_finiteMax (fun i => (child i).value g) i
    have h₂ := (ih i).trans (le_finiteMax (fun i => (child i).cooperate b) i)
    change (child i).value f-finiteMax (fun i => (child i).value g)≤_
    linarith
  | minChoice n child ih =>
    change finiteMin (fun i => (child i).value f)-finiteMin (fun i => (child i).value g)≤
      finiteMax (fun i => (child i).cooperate b)
    let i := argmin (fun i => (child i).value g)
    have h₁ : finiteMin (fun i => (child i).value f)≤(child i).value f := finiteMin_le _ _
    have h₂ := (ih i).trans (le_finiteMax (fun i => (child i).cooperate b) i)
    change finiteMin (fun i => (child i).value f)-(child i).value g≤_
    linarith
  | chance n w hw mass child ih =>
    simp only [value,cooperate,← Finset.sum_sub_distrib,← mul_sub]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i))

theorem cooperate_add_le (tree : TurnTree L) (f g : L → ℝ) :
    tree.cooperate (fun l => f l+g l)≤tree.cooperate f+tree.cooperate g := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih =>
    apply finiteMax_le
    intro i
    exact (ih i).trans (add_le_add (le_finiteMax (fun i => (child i).cooperate f) i)
      (le_finiteMax (fun i => (child i).cooperate g) i))
  | minChoice n child ih =>
    apply finiteMax_le
    intro i
    exact (ih i).trans (add_le_add (le_finiteMax (fun i => (child i).cooperate f) i)
      (le_finiteMax (fun i => (child i).cooperate g) i))
  | chance n w hw mass child ih =>
    simp only [cooperate,← Finset.sum_add_distrib,← mul_add]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih i) (hw i))

end TurnTree
end
end FiniteRange.Games
