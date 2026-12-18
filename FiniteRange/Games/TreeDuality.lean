import FiniteRange.Games.RetainedBlocks
import FiniteRange.Games.FieldTransform
import FiniteRange.Games.TreeTotal

/-! O4: actual role reflection preserves the retained branches, the
decision gap sizes, and positive expected progress. -/

open MeasureTheory Filter
open scoped Classical

namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A : Type*}

def dual : TurnTree A→TurnTree A
  | .leaf a => .leaf a
  | .maxChoice n child => .minChoice n (fun i => dual (child i))
  | .minChoice n child => .maxChoice n (fun i => dual (child i))
  | .chance n w hp mass child => .chance n w hp mass (fun i => dual (child i))

theorem dual_value_neg (tree : TurnTree A) (f : A→ℝ) :
    tree.dual.value (fun a=> -f a)= -tree.value f := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih => simp only [dual,value,ih,finiteMin_neg]
  | minChoice n child ih => simp only [dual,value,ih,finiteMax_neg]
  | chance n w hp mass child ih => simp only [dual,value,ih,mul_neg,Finset.sum_neg_distrib]

theorem dual_cooperate (tree : TurnTree A) (f : A→ℝ) : tree.dual.cooperate f=tree.cooperate f := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih => simp only [dual,cooperate,ih]
  | minChoice n child ih => simp only [dual,cooperate,ih]
  | chance n w hp mass child ih => simp only [dual,cooperate,ih]

theorem keepMinNode_eq_set {n : ℕ} {s t : Finset (Fin (n+1))} (hs : s.Nonempty) (ht : t.Nonempty)
    (child : Fin (n+1)→TurnTree A) (h : s=t) : keepMinNode s hs child=keepMinNode t ht child := by
  subst t
  rfl

theorem keepMaxNode_eq_set {n : ℕ} {s t : Finset (Fin (n+1))} (hs : s.Nonempty) (ht : t.Nonempty)
    (child : Fin (n+1)→TurnTree A) (h : s=t) : keepMaxNode s hs child=keepMaxNode t ht child := by
  subst t
  rfl

theorem dual_orderedRetained_neg (tree : TurnTree A) (f : A→ℝ) :
    tree.dual.orderedRetained (fun a=> -f a)=(tree.orderedRetained f).dual := by
  induction tree with
  | leaf a => rfl
  | maxChoice n child ih =>
    have he : minOptimalSet (fun a=> -f a) (fun i => (child i).dual)=maxOptimalSet f child := by
      ext i
      simp only [minOptimalSet,maxOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,dual_value_neg,finiteMin_neg,neg_inj]
    simp only [dual,orderedRetained,ih]
    change keepMinNode _ _ (fun i => (orderedRetained f (child i)).dual)=keepMinNode _ _ (fun i => (orderedRetained f (child i)).dual)
    exact keepMinNode_eq_set _ _ _ he
  | minChoice n child ih =>
    have he : maxOptimalSet (fun a=> -f a) (fun i => (child i).dual)=minOptimalSet f child := by
      ext i
      simp only [minOptimalSet,maxOptimalSet,Finset.mem_filter,Finset.mem_univ,true_and,dual_value_neg,finiteMax_neg,neg_inj]
    simp only [dual,orderedRetained,ih]
    change keepMaxNode _ _ (fun i => (orderedRetained f (child i)).dual)=keepMaxNode _ _ (fun i => (orderedRetained f (child i)).dual)
    exact keepMaxNode_eq_set _ _ _ he
  | chance n w hp mass child ih => simp only [dual,orderedRetained,ih]

theorem dual_separatedGaps_neg (tree : TurnTree A) (f : A→ℝ) (κ : ℝ)
    (h : tree.separatedGaps f κ) : tree.dual.separatedGaps (fun a=> -f a) κ := by
  induction tree with
  | leaf a => trivial
  | maxChoice n child ih =>
    refine ⟨fun i=>?_,fun i=>ih i (h.2 i)⟩
    change (child i).dual.value (fun a=> -f a)-(.maxChoice n child : TurnTree A).dual.value (fun a=> -f a)=0 ∨
      κ≤(child i).dual.value (fun a=> -f a)-(.maxChoice n child : TurnTree A).dual.value (fun a=> -f a)
    rw [dual_value_neg,dual_value_neg,neg_sub_neg]
    exact h.1 i
  | minChoice n child ih =>
    refine ⟨fun i=>?_,fun i=>ih i (h.2 i)⟩
    change (.minChoice n child : TurnTree A).dual.value (fun a=> -f a)-(child i).dual.value (fun a=> -f a)=0 ∨
      κ≤(.minChoice n child : TurnTree A).dual.value (fun a=> -f a)-(child i).dual.value (fun a=> -f a)
    rw [dual_value_neg,dual_value_neg,neg_sub_neg]
    exact h.1 i
  | chance n w hp mass child ih => exact fun i => ih i (h i)

theorem dual_gain (tree : TurnTree A) (f : A→ℝ) (a : ℝ)
    (h : ∀ p : MaxTurnPlan tree, ∀ q : MinTurnPlan tree, a≤tree.planValue f p q) :
    ∀ p : MaxTurnPlan tree.dual, ∀ q : MinTurnPlan tree.dual, a≤tree.dual.planValue f p q := by
  obtain ⟨p,q,hpq⟩ := tree.cooperate_attained (fun l=> -f l)
  have hp := h p q
  have he (t : TurnTree A) (p : MaxTurnPlan t) (q : MinTurnPlan t) :
      t.planValue (fun l=> -f l) p q= -t.planValue f p q := by
    simpa using t.planValue_affine p q f (-1) 0
  rw [he] at hpq
  intro p q
  have hh := tree.dual.planValue_le_cooperate (fun l => -f l) p q
  rw [dual_cooperate,he,← hpq] at hh
  linarith

theorem dual_total_neg {X : Type*} [AddCommGroup X] (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (n : ℕ) (x : X) : tree.dual.total q (fun y a => -g y a) n x= -tree.total q g n x := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih,← neg_add]
    exact tree.dual_value_neg _

end TurnTree

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

def negPayoffField (g : Ω→PayoffField (Site d) A Unit) : Ω→PayoffField (Site d) A Unit :=
  fun ω x a i => -g ω x a i

theorem negPayoffField_standing (g : Ω→PayoffField (Site d) A Unit) {M : ℝ}
    (h : StandingHypotheses μ g M) : StandingHypotheses μ (negPayoffField g) M := by
  let f : SiteVector A Unit→SiteVector A Unit := fun a i j => -a i j
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have he : Measurable (fun a : SiteVector A Unit => a i j) := (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact he.neg
  refine ⟨h.bound_nonneg,transformField_measurable f hf g h.measurable,?_,
    transformField_stationary f hf g h.measurable h.stationary,transformField_finiteRange f hf g _ h.finiteRange⟩
  filter_upwards [h.bounded] with ω hω x i j
  simpa [negPayoffField] using hω x i j

end
end FiniteRange.Games
