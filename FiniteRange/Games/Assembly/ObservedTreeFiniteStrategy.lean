import FiniteRange.Games.Assembly.ObservedTreePolicy

/-! S1. Backward-induction policies on a finite observed horizon,
viewed as policies on arbitrary future histories. -/
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

def finiteMaxPolicy (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (a b : ℝ) (N : ℕ) :
    MaxObservedPolicy tree X :=
  fun h x => tree.maxPlan (fun l => a*g x l+b*tree.weightedValue q g a b (N-h.length-1) (x+q l))

def finiteMinPolicy (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (a b : ℝ) (N : ℕ) :
    MinObservedPolicy tree X :=
  fun h x => tree.minPlan (fun l => a*g x l+b*tree.weightedValue q g a b (N-h.length-1) (x+q l))

theorem finiteMax_guarantee (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (a b : ℝ) (hb : 0≤b) (N : ℕ) (min : MinObservedPolicy tree X)
    (n : ℕ) (h : ObservedHistory A) (x : X) (hN : h.length+n=N) :
    tree.weightedValue q g a b n x≤tree.observedPolicyPayoff q g a b
      (tree.finiteMaxPolicy q g a b N) min n h x := by
  let max := tree.finiteMaxPolicy q g a b N
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    let f := fun l => a*g x l+b*tree.weightedValue q g a b n (x+q l)
    let F := fun t l => a*g x l+b*tree.observedPolicyPayoff q g a b max min n ((t,l)::h) (x+q l)
    have hmax : max h x=tree.maxPlan f := by
      dsimp [max,finiteMaxPolicy,f]
      rw [show N-h.length-1=n by omega]
    have hplan := tree.maxPlan_guarantee f (min h x)
    rw [← hmax,← tree.trailPlanValue_leafOnly f (max h x) (min h x) []] at hplan
    have hcmp (t : List ℕ) (l : A) : f l≤F t l := by
      dsimp [f,F]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (ih ((t,l)::h) (x+q l) (by simp; omega)) hb) _
    exact hplan.trans (tree.trailPlanValue_mono (f:=fun _ l => f l) (g:=F) hcmp
      (max h x) (min h x) [])

theorem finiteMin_guarantee (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (a b : ℝ) (hb : 0≤b) (N : ℕ) (max : MaxObservedPolicy tree X)
    (n : ℕ) (h : ObservedHistory A) (x : X) (hN : h.length+n=N) :
    tree.observedPolicyPayoff q g a b max (tree.finiteMinPolicy q g a b N) n h x≤
      tree.weightedValue q g a b n x := by
  let min := tree.finiteMinPolicy q g a b N
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    let f := fun l => a*g x l+b*tree.weightedValue q g a b n (x+q l)
    let F := fun t l => a*g x l+b*tree.observedPolicyPayoff q g a b max min n ((t,l)::h) (x+q l)
    have hmin : min h x=tree.minPlan f := by
      dsimp [min,finiteMinPolicy,f]
      rw [show N-h.length-1=n by omega]
    have hplan := tree.minPlan_guarantee f (max h x)
    rw [← hmin,← tree.trailPlanValue_leafOnly f (max h x) (min h x) []] at hplan
    have hcmp (t : List ℕ) (l : A) : F t l≤f l := by
      dsimp [f,F]
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (ih ((t,l)::h) (x+q l) (by simp; omega)) hb) _
    exact (tree.trailPlanValue_mono (f:=F) (g:=fun _ l => f l) hcmp (max h x) (min h x) []).trans hplan

theorem observed_finite_strategic (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    (a b : ℝ) (hb : 0≤b) (n : ℕ) :
    ∃ max : MaxObservedPolicy tree X, ∃ min : MinObservedPolicy tree X,
      (∀ x, tree.observedPolicyPayoff q g a b max min n [] x=tree.weightedValue q g a b n x) ∧
      (∀ op : MinObservedPolicy tree X, ∀ x,
        tree.weightedValue q g a b n x≤tree.observedPolicyPayoff q g a b max op n [] x) ∧
      (∀ op : MaxObservedPolicy tree X, ∀ x,
        tree.observedPolicyPayoff q g a b op min n [] x≤tree.weightedValue q g a b n x) := by
  refine ⟨tree.finiteMaxPolicy q g a b n,tree.finiteMinPolicy q g a b n,?_,?_,?_⟩
  · intro x
    exact le_antisymm (tree.finiteMin_guarantee q g a b hb n _ n [] x (by simp))
      (tree.finiteMax_guarantee q g a b hb n _ n [] x (by simp))
  · intro op x
    exact tree.finiteMax_guarantee q g a b hb n op n [] x (by simp)
  · intro op x
    exact tree.finiteMin_guarantee q g a b hb n op n [] x (by simp)

end TurnTree
end
end FiniteRange.Games
