import FiniteRange.Games.Assembly.ObservedTreeDiscount

/-! S1. Actual contingent policies for repeated observed trees. The path
of public branch indices within each turn, and all prior such paths and
leaf labels, are retained; the players may act on their entire history. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

/-- The indices in a completed turn are stored in reverse order.
Distinct public node paths are retained even when their leaf labels agree. -/
def trailPlanValue (pay : List ℕ→A→ℝ) : (tree : TurnTree A)→
    MaxTurnPlan tree→MinTurnPlan tree→List ℕ→ℝ
  | .leaf a,_,_,h => pay h a
  | .maxChoice _ child,.maxChoice i p,.maxChoice q,h =>
    trailPlanValue pay (child i) p (q i) (i.val::h)
  | .minChoice _ child,.minChoice p,.minChoice i q,h =>
    trailPlanValue pay (child i) (p i) q (i.val::h)
  | .chance _ w _ _ child,.chance p,.chance q,h =>
    ∑ i,w i*trailPlanValue pay (child i) (p i) (q i) (i.val::h)

theorem trailPlanValue_leafOnly (tree : TurnTree A) (f : A→ℝ)
    (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (h : List ℕ) :
    tree.trailPlanValue (fun _ a => f a) p q h=tree.planValue f p q := by
  induction tree generalizing h with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i p (q i) _
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (p i) q _
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [trailPlanValue,planValue,ih]

theorem trailPlanValue_mono (tree : TurnTree A) {f g : List ℕ→A→ℝ}
    (hp : ∀ h a, f h a≤g h a)
    (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (h : List ℕ) :
    tree.trailPlanValue f p q h≤tree.trailPlanValue g p q h := by
  induction tree generalizing h with
  | leaf a => cases p; cases q; exact hp h a
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i p (q i) _
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (p i) q _
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (p i) (q i) _) (hw i)

theorem trailPlanValue_add_const (tree : TurnTree A) (f : List ℕ→A→ℝ)
    (c : ℝ) (p : MaxTurnPlan tree) (q : MinTurnPlan tree) (h : List ℕ) :
    tree.trailPlanValue (fun h a => f h a+c) p q h=tree.trailPlanValue f p q h+c := by
  induction tree generalizing h with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i p (q i) _
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (p i) q _
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [trailPlanValue,ih,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,mass,one_mul]

theorem trailPlanValue_const (tree : TurnTree A) (c : ℝ) (p : MaxTurnPlan tree)
    (q : MinTurnPlan tree) (h : List ℕ) :
    tree.trailPlanValue (fun _ _ => c) p q h=c := by
  induction tree generalizing h with
  | leaf a => cases p; cases q; rfl
  | maxChoice n child ih =>
    cases p with | maxChoice i p =>
    cases q with | maxChoice q =>
    exact ih i p (q i) _
  | minChoice n child ih =>
    cases p with | minChoice p =>
    cases q with | minChoice i q =>
    exact ih i (p i) q _
  | chance n w hw mass child ih =>
    cases p with | chance p =>
    cases q with | chance q =>
    simp only [trailPlanValue,ih,← Finset.sum_mul,mass,one_mul]

theorem trailPlanValue_abs_sub_le (tree : TurnTree A) {f g : List ℕ→A→ℝ} {C : ℝ}
    (hp : ∀ h a, |f h a-g h a|≤C) (p : MaxTurnPlan tree) (q : MinTurnPlan tree)
    (h : List ℕ) : |tree.trailPlanValue f p q h-tree.trailPlanValue g p q h|≤C := by
  have hu := tree.trailPlanValue_mono (f:=f) (g:=fun t l => g t l+C)
    (fun t l => by linarith only [(abs_le.mp (hp t l)).2]) p q h
  have hl := tree.trailPlanValue_mono (f:=g) (g:=fun t l => f t l+C)
    (fun t l => by linarith only [(abs_le.mp (hp t l)).1]) p q h
  rw [trailPlanValue_add_const] at hu hl
  exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩

abbrev ObservedHistory (A : Type*) := List (List ℕ × A)
abbrev MaxObservedPolicy (tree : TurnTree A) (X : Type*) :=
  ObservedHistory A→X→MaxTurnPlan tree
abbrev MinObservedPolicy (tree : TurnTree A) (X : Type*) :=
  ObservedHistory A→X→MinTurnPlan tree

/-- Expected finite weighted payment for actual policy choices on a
repeated observed turn tree. The policy sees all public previous turns. -/
def observedPolicyPayoff (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (a b : ℝ)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X) :
    ℕ→ObservedHistory A→X→ℝ
  | 0,_,_ => 0
  | n+1,h,x => tree.trailPlanValue (fun t l => a*g x l+
      b*observedPolicyPayoff tree q g a b max min n ((t,l)::h) (x+q l))
      (max h x) (min h x) []

theorem observedPolicyPayoff_bound (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {a b M : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : ∀ x l, |g x l|≤M)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X) (n : ℕ)
    (h : ObservedHistory A) (x : X) :
    |tree.observedPolicyPayoff q g a b max min n h x|≤a*M*weightMass b n := by
  induction n generalizing h x with
  | zero => simp [observedPolicyPayoff,weightMass]
  | succ n ih =>
    let f := fun t l => a*g x l+b*tree.observedPolicyPayoff q g a b max min n ((t,l)::h) (x+q l)
    have hu := tree.trailPlanValue_mono (f:=f) (g:=fun _ _ => a*M*weightMass b (n+1))
      (fun t l => by
        dsimp [f]; rw [weightMass]
        have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hg x l)).2 ha
        have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (ih ((t,l)::h) (x+q l))).2 hb
        linarith only [h₁,h₂]) (max h x) (min h x) []
    have hl := tree.trailPlanValue_mono (f:=fun _ _ => -(a*M*weightMass b (n+1))) (g:=f)
      (fun t l => by
        dsimp [f]; rw [weightMass]
        have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hg x l)).1 ha
        have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (ih ((t,l)::h) (x+q l))).1 hb
        linarith only [h₁,h₂]) (max h x) (min h x) []
    rw [trailPlanValue_const] at hu hl
    exact abs_le.mpr ⟨hl,hu⟩

theorem observedDiscount_bound (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0≤r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X) (n : ℕ)
    (h : ObservedHistory A) (x : X) :
    |tree.observedPolicyPayoff q g r (1-r) max min n h x|≤M := by
  have hh := tree.observedPolicyPayoff_bound q g hr (sub_nonneg.mpr hr') hg max min n h x
  rw [mul_comm r M,mul_assoc,weightMass_discount] at hh
  exact hh.trans (by nlinarith [mul_nonneg hM (pow_nonneg (sub_nonneg.mpr hr') n)])

theorem observedDiscount_tail (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0≤r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X)
    (n m : ℕ) (h : ObservedHistory A) (x : X) :
    |tree.observedPolicyPayoff q g r (1-r) max min (n+m) h x-
      tree.observedPolicyPayoff q g r (1-r) max min n h x|≤(1-r)^n*M := by
  induction n generalizing h x with
  | zero => simpa [observedPolicyPayoff] using
      tree.observedDiscount_bound q g hr hr' hM hg max min m h x
  | succ n ih =>
    rw [Nat.succ_add]
    change |tree.trailPlanValue (fun t l => r*g x l+(1-r)*
      tree.observedPolicyPayoff q g r (1-r) max min (n+m) ((t,l)::h) (x+q l)) (max h x) (min h x) []-
      tree.trailPlanValue (fun t l => r*g x l+(1-r)*
      tree.observedPolicyPayoff q g r (1-r) max min n ((t,l)::h) (x+q l)) (max h x) (min h x) []|≤_
    apply tree.trailPlanValue_abs_sub_le
    intro t l
    rw [show r*g x l+(1-r)*tree.observedPolicyPayoff q g r (1-r) max min (n+m) ((t,l)::h) (x+q l)-
      (r*g x l+(1-r)*tree.observedPolicyPayoff q g r (1-r) max min n ((t,l)::h) (x+q l))=
      (1-r)*(tree.observedPolicyPayoff q g r (1-r) max min (n+m) ((t,l)::h) (x+q l)-
        tree.observedPolicyPayoff q g r (1-r) max min n ((t,l)::h) (x+q l)) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hr'),pow_succ]
    exact (mul_le_mul_of_nonneg_left (ih ((t,l)::h) (x+q l)) (sub_nonneg.mpr hr')).trans_eq (by ring)

def observedInfiniteDiscount (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (r : ℝ)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X)
    (h : ObservedHistory A) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ => tree.observedPolicyPayoff q g r (1-r) max min n h x)

theorem observedDiscount_tendsto (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (max : MaxObservedPolicy tree X) (min : MinObservedPolicy tree X)
    (h : ObservedHistory A) (x : X) :
    Tendsto (fun n : ℕ => tree.observedPolicyPayoff q g r (1-r) max min n h x) atTop
      (𝓝 (tree.observedInfiniteDiscount q g r max min h x)) := by
  have ht : Tendsto (fun n : ℕ => (1-r)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).mul_const M
  have hc : CauchySeq (fun n => tree.observedPolicyPayoff q g r (1-r) max min n h x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
    refine ⟨N,fun n hn m hm => ?_⟩
    rcases le_total n m with hnm|hmn
    · rw [Real.dist_eq,abs_sub_comm,← Nat.add_sub_of_le hnm]
      exact (tree.observedDiscount_tail q g hr.le hr' hM hg max min n (m-n) h x).trans_lt (hN n hn)
    · rw [Real.dist_eq,← Nat.add_sub_of_le hmn]
      exact (tree.observedDiscount_tail q g hr.le hr' hM hg max min m (n-m) h x).trans_lt (hN m hm)
  unfold observedInfiniteDiscount
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

end TurnTree
end
end FiniteRange.Games
