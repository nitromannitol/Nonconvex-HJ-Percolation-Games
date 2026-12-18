import FiniteRange.Games.Assembly.ObservedTreePolicy
import FiniteRange.Games.TreeVisits

/-! S1/S2. A single actual observed-history policy with bounded expected
first hitting time gives the finite strategic hitting criterion for the
fixed observed turn tree, for either visiting player. -/
open scoped Classical
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

def observedHittingPayoff (tree : TurnTree A) (q : A→X) (y : X)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X) :
    ℕ→ObservedHistory A→X→ℝ
  | 0,_,_ => 0
  | n+1,h,x => if x=y then 0 else 1+tree.trailPlanValue
      (fun t a => observedHittingPayoff tree q y max min n ((t,a)::h) (x+q a))
      (max h x) (min h x) []

def ForcesObservedMinVisit (tree : TurnTree A) (q : A→X) (x y : X) (C : ℝ) : Prop :=
  ∃ min : MinObservedPolicy tree X, ∀ max : MaxObservedPolicy tree X, ∀ n : ℕ,
    tree.observedHittingPayoff q y max min n [] x≤C

def ForcesObservedMaxVisit (tree : TurnTree A) (q : A→X) (x y : X) (C : ℝ) : Prop :=
  ∃ max : MaxObservedPolicy tree X, ∀ min : MinObservedPolicy tree X, ∀ n : ℕ,
    tree.observedHittingPayoff q y max min n [] x≤C

def hittingMaxPolicy (tree : TurnTree A) (q : A→X) (y : X) (N : ℕ) :
    MaxObservedPolicy tree X :=
  fun h x => tree.maxPlan (fun a => tree.hittingValue q y (N-h.length-1) (x+q a))

def dualHittingMinPolicy (tree : TurnTree A) (q : A→X) (y : X) (N : ℕ) :
    MinObservedPolicy tree X :=
  fun h x => tree.minPlan (fun a => -tree.dual.hittingValue q y (N-h.length-1) (x+q a))

theorem hittingMaxPolicy_lower (tree : TurnTree A) (q : A→X) (y : X) (N : ℕ)
    (min : MinObservedPolicy tree X) (n : ℕ) (h : ObservedHistory A) (x : X)
    (hN : h.length+n=N) :
    tree.hittingValue q y n x≤tree.observedHittingPayoff q y (tree.hittingMaxPolicy q y N) min n h x := by
  let max := tree.hittingMaxPolicy q y N
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x=y
    · simp [hittingValue,observedHittingPayoff,hx]
    rw [hittingValue,observedHittingPayoff,if_neg hx,if_neg hx]
    let f := fun a => tree.hittingValue q y n (x+q a)
    let F := fun t a => tree.observedHittingPayoff q y max min n ((t,a)::h) (x+q a)
    have hmax : max h x=tree.maxPlan f := by
      dsimp [max,hittingMaxPolicy,f]
      rw [show N-h.length-1=n by omega]
    have hplan := tree.maxPlan_guarantee f (min h x)
    rw [← hmax,← tree.trailPlanValue_leafOnly f (max h x) (min h x) []] at hplan
    have hcmp (t : List ℕ) (a : A) : f a≤F t a := ih ((t,a)::h) (x+q a) (by simp; omega)
    exact add_le_add_right (hplan.trans (tree.trailPlanValue_mono (f:=fun _ a => f a)
      (g:=F) hcmp (max h x) (min h x) [])) _

theorem dualHittingMinPolicy_lower (tree : TurnTree A) (q : A→X) (y : X) (N : ℕ)
    (max : MaxObservedPolicy tree X) (n : ℕ) (h : ObservedHistory A) (x : X)
    (hN : h.length+n=N) :
    tree.dual.hittingValue q y n x≤tree.observedHittingPayoff q y max (tree.dualHittingMinPolicy q y N) n h x := by
  let min := tree.dualHittingMinPolicy q y N
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x=y
    · simp [hittingValue,observedHittingPayoff,hx]
    rw [hittingValue,observedHittingPayoff,if_neg hx,if_neg hx]
    let f := fun a => tree.dual.hittingValue q y n (x+q a)
    let F := fun t a => tree.observedHittingPayoff q y max min n ((t,a)::h) (x+q a)
    have hmin : min h x=tree.minPlan (fun a => -f a) := by
      dsimp [min,dualHittingMinPolicy,f]
      rw [show N-h.length-1=n by omega]
    have hplan := tree.minPlan_guarantee (fun a => -f a) (max h x)
    rw [← hmin] at hplan
    have he : tree.planValue (fun a => -f a) (max h x) (min h x)=
        -(tree.planValue f (max h x) (min h x)) := by
      simpa only [neg_one_mul,add_zero] using tree.planValue_affine (max h x) (min h x) f (-1) 0
    rw [he,← tree.trailPlanValue_leafOnly f (max h x) (min h x) []] at hplan
    have hdual := tree.dual_value_neg (fun a => -f a)
    simp only [neg_neg] at hdual
    have hlo : tree.dual.value f≤tree.trailPlanValue (fun _ a => f a) (max h x) (min h x) [] := by
      linarith only [hplan,hdual]
    have hcmp (t : List ℕ) (a : A) : f a≤F t a := ih ((t,a)::h) (x+q a) (by simp; omega)
    exact add_le_add_right (hlo.trans (tree.trailPlanValue_mono (f:=fun _ a => f a)
      (g:=F) hcmp (max h x) (min h x) [])) _

theorem ForcesObservedMinVisit.finite {tree : TurnTree A} {q : A→X} {x y : X} {C : ℝ}
    (h : tree.ForcesObservedMinVisit q x y C) : tree.MinTreeVisit q x y C := by
  obtain ⟨min,hmin⟩ := h
  intro n
  have hh := (tree.hittingMaxPolicy_lower q y n min n [] x (by simp)).trans
    (hmin (tree.hittingMaxPolicy q y n) n)
  let f := fun w : List A => (hittingTurns q y x w:ℝ)
  rw [tree.hittingValue_pathTree] at hh
  exact ⟨(tree.pathTree n).minPlan f,fun P => ((tree.pathTree n).minPlan_guarantee f P).trans hh⟩

theorem ForcesObservedMaxVisit.finite {tree : TurnTree A} {q : A→X} {x y : X} {C : ℝ}
    (h : tree.ForcesObservedMaxVisit q x y C) : tree.MaxTreeVisit q x y C := by
  obtain ⟨max,hmax⟩ := h
  intro n
  have hh := (tree.dualHittingMinPolicy_lower q y n max n [] x (by simp)).trans
    (hmax (tree.dualHittingMinPolicy q y n) n)
  let f := fun w : List A => (hittingTurns q y x w:ℝ)
  let T := tree.pathTree n
  rw [tree.dual.hittingValue_pathTree,← tree.dual_pathTree] at hh
  let P := T.maxPlan (fun a => -f a)
  refine ⟨P,fun Q => ?_⟩
  have hP := T.maxPlan_guarantee (fun a => -f a) Q
  change T.value (fun a => -f a)≤T.planValue (fun a => -f a) P Q at hP
  have he : T.planValue (fun a => -f a) P Q= -(T.planValue f P Q) := by
    simpa only [neg_one_mul,add_zero] using T.planValue_affine P Q f (-1) 0
  rw [he] at hP
  have hdual := T.dual_value_neg (fun a => -f a)
  simp only [neg_neg] at hdual
  change T.dual.value f≤C at hh
  linarith only [hP,hdual,hh]

end TurnTree
end
end FiniteRange.Games
