import FiniteRange.Games.Assembly.ObservedTreePolicy
import FiniteRange.Games.TreeBind

/-! S1. Stationary contingent plans attaining both sides of the actual
infinite discounted game against every observed-history opponent. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

def discountMaxPolicy (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (r : ℝ) :
    MaxObservedPolicy tree X :=
  fun _ x => tree.maxPlan (fun l => r*g x l+(1-r)*tree.discountValue q g r (x+q l))

def discountMinPolicy (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (r : ℝ) :
    MinObservedPolicy tree X :=
  fun _ x => tree.minPlan (fun l => r*g x l+(1-r)*tree.discountValue q g r (x+q l))

theorem discountMax_trunc_guarantee (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (min : MinObservedPolicy tree X) (n : ℕ) (h : ObservedHistory A) (x : X) :
    tree.discountValue q g r x≤tree.observedPolicyPayoff q g r (1-r)
      (tree.discountMaxPolicy q g r) min n h x+(1-r)^n*M := by
  let max := tree.discountMaxPolicy q g r
  let V := tree.discountValue q g r
  induction n generalizing h x with
  | zero => simpa [observedPolicyPayoff] using (abs_le.mp (tree.discountValue_bound q g hr hr' hM hg x)).2
  | succ n ih =>
    let f := fun l => r*g x l+(1-r)*V (x+q l)
    let F := fun t l => r*g x l+(1-r)*tree.observedPolicyPayoff q g r (1-r) max min n ((t,l)::h) (x+q l)
    let C := (1-r)^(n+1)*M
    have hconst : tree.value f=V x := tree.discountValue_fixed q g hr hr' hM hg x
    have hmax : max h x=tree.maxPlan f := rfl
    have hplan := tree.maxPlan_guarantee f (min h x)
    rw [← hmax,← tree.trailPlanValue_leafOnly f (max h x) (min h x) []] at hplan
    have hcmp : ∀ t l, f l≤F t l+C := by
      intro t l
      have hi := mul_le_mul_of_nonneg_left (ih ((t,l)::h) (x+q l)) (sub_nonneg.mpr hr')
      dsimp [f,F,C,V,max]
      rw [pow_succ]
      linarith only [hi]
    have hh := tree.trailPlanValue_mono (f:=fun _ l => f l) (g:=fun t l => F t l+C)
      hcmp (max h x) (min h x) []
    rw [trailPlanValue_add_const] at hh
    rw [hconst] at hplan
    exact hplan.trans hh

theorem discountMin_trunc_guarantee (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (max : MaxObservedPolicy tree X) (n : ℕ) (h : ObservedHistory A) (x : X) :
    tree.observedPolicyPayoff q g r (1-r)
      max (tree.discountMinPolicy q g r) n h x≤tree.discountValue q g r x+(1-r)^n*M := by
  let min := tree.discountMinPolicy q g r
  let V := tree.discountValue q g r
  induction n generalizing h x with
  | zero =>
    have h := (abs_le.mp (tree.discountValue_bound q g hr hr' hM hg x)).1
    simp [observedPolicyPayoff]
    linarith
  | succ n ih =>
    let f := fun l => r*g x l+(1-r)*V (x+q l)
    let F := fun t l => r*g x l+(1-r)*tree.observedPolicyPayoff q g r (1-r) max min n ((t,l)::h) (x+q l)
    let C := (1-r)^(n+1)*M
    have hconst : tree.value f=V x := tree.discountValue_fixed q g hr hr' hM hg x
    have hmin : min h x=tree.minPlan f := rfl
    have hplan := tree.minPlan_guarantee f (max h x)
    rw [← hmin,← tree.trailPlanValue_leafOnly f (max h x) (min h x) []] at hplan
    have hcmp : ∀ t l, F t l≤f l+C := by
      intro t l
      have hi := mul_le_mul_of_nonneg_left (ih ((t,l)::h) (x+q l)) (sub_nonneg.mpr hr')
      dsimp [f,F,C,V,min]
      rw [pow_succ]
      linarith only [hi]
    have hh := tree.trailPlanValue_mono (f:=F) (g:=fun _ l => f l+C)
      hcmp (max h x) (min h x) []
    rw [trailPlanValue_add_const] at hh
    rw [hconst] at hplan
    exact hh.trans (add_le_add_left hplan C)

theorem discountMax_guarantee (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (min : MinObservedPolicy tree X) (h : ObservedHistory A) (x : X) :
    tree.discountValue q g r x≤tree.observedInfiniteDiscount q g r
      (tree.discountMaxPolicy q g r) min h x := by
  have ht : Tendsto (fun n : ℕ => (1-r)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).mul_const M
  have hpay := tree.observedDiscount_tendsto q g hr hr' hM hg (tree.discountMaxPolicy q g r) min h x
  have hh := le_of_tendsto_of_tendsto' tendsto_const_nhds (hpay.add ht)
    (fun n => tree.discountMax_trunc_guarantee q g hr hr' hM hg min n h x)
  simpa only [add_zero] using hh

theorem discountMin_guarantee (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (max : MaxObservedPolicy tree X) (h : ObservedHistory A) (x : X) :
    tree.observedInfiniteDiscount q g r max (tree.discountMinPolicy q g r) h x≤
      tree.discountValue q g r x := by
  have ht : Tendsto (fun n : ℕ => (1-r)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).mul_const M
  have hpay := tree.observedDiscount_tendsto q g hr hr' hM hg max (tree.discountMinPolicy q g r) h x
  have hh := le_of_tendsto_of_tendsto' hpay (tendsto_const_nhds.add ht)
    (fun n => tree.discountMin_trunc_guarantee q g hr hr' hM hg max n h x)
  simpa only [add_zero] using hh

theorem observed_discount_strategic (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M) :
    ∃ max : MaxObservedPolicy tree X, ∃ min : MinObservedPolicy tree X,
      (∀ h x, tree.observedInfiniteDiscount q g r max min h x=tree.discountValue q g r x) ∧
      (∀ op : MinObservedPolicy tree X, ∀ h x,
        tree.discountValue q g r x≤tree.observedInfiniteDiscount q g r max op h x) ∧
      (∀ op : MaxObservedPolicy tree X, ∀ h x,
        tree.observedInfiniteDiscount q g r op min h x≤tree.discountValue q g r x) := by
  refine ⟨tree.discountMaxPolicy q g r,tree.discountMinPolicy q g r,?_,?_,?_⟩
  · intro h x
    exact le_antisymm (tree.discountMin_guarantee q g hr hr' hM hg _ h x)
      (tree.discountMax_guarantee q g hr hr' hM hg _ h x)
  · exact tree.discountMax_guarantee q g hr hr' hM hg
  · exact tree.discountMin_guarantee q g hr hr' hM hg

end TurnTree
end
end FiniteRange.Games
