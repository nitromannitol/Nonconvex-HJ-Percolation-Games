import FiniteRange.Games.TreeTotal
import FiniteRange.Games.Discount

/-! S1. Ordinary weighted finite evaluations on an observed turn tree,
their normalized infinite discount and bounded fixed-point uniqueness. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section
namespace TurnTree
variable {A X : Type*} [AddCommGroup X]

def weightedValue (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (a b : ℝ) :
    ℕ→X→ℝ
  | 0,_ => 0
  | n+1,x => tree.value (fun l => a*g x l+b*weightedValue tree q g a b n (x+q l))

theorem weightedValue_total (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (n : ℕ) (x : X) :
    tree.weightedValue q g 1 1 n x=tree.total q g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [weightedValue,total,one_mul,ih]

theorem weightedValue_bound (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {a b M : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hg : ∀ x l, |g x l|≤M) (n : ℕ) (x : X) :
    |tree.weightedValue q g a b n x|≤a*M*weightMass b n := by
  induction n generalizing x with
  | zero => simp [weightedValue,weightMass]
  | succ n ih =>
    apply abs_le.mpr
    constructor
    · rw [← tree.value_const (-(a*M*weightMass b (n+1)))]
      apply tree.value_mono
      intro l
      rw [weightMass]
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hg x l)).1 ha
      have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (ih (x+q l))).1 hb
      linarith only [h₁,h₂]
    · rw [← tree.value_const (a*M*weightMass b (n+1))]
      apply tree.value_mono
      intro l
      rw [weightMass]
      have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hg x l)).2 ha
      have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (ih (x+q l))).2 hb
      linarith only [h₁,h₂]

def discountTrunc (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (r : ℝ) :=
  tree.weightedValue q g r (1-r)

def discountValue (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) (r : ℝ) (x : X) : ℝ :=
  limUnder atTop (fun n : ℕ => tree.discountTrunc q g r n x)

theorem discountTrunc_bound (tree : TurnTree A) (q : A→X) (g : X→A→ℝ)
    {r M : ℝ} (hr : 0≤r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (n : ℕ) (x : X) : |tree.discountTrunc q g r n x|≤M := by
  have h := tree.weightedValue_bound q g hr (sub_nonneg.mpr hr') hg n x
  change |tree.discountTrunc q g r n x|≤_ at h
  rw [mul_comm r M, mul_assoc,weightMass_discount] at h
  exact h.trans (by nlinarith [mul_nonneg hM (pow_nonneg (sub_nonneg.mpr hr') n)])

theorem discountTrunc_tail (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {r M : ℝ}
    (hr : 0≤r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (n m : ℕ) (x : X) :
    |tree.discountTrunc q g r (n+m) x-tree.discountTrunc q g r n x|≤(1-r)^n*M := by
  induction n generalizing x with
  | zero => simpa [discountTrunc,weightedValue] using tree.discountTrunc_bound q g hr hr' hM hg m x
  | succ n ih =>
    rw [Nat.succ_add]
    change |tree.value (fun l => r*g x l+(1-r)*tree.discountTrunc q g r (n+m) (x+q l))-
      tree.value (fun l => r*g x l+(1-r)*tree.discountTrunc q g r n (x+q l))|≤_
    apply tree.value_abs_sub_le
    intro l
    rw [show r*g x l+(1-r)*tree.discountTrunc q g r (n+m) (x+q l)-
      (r*g x l+(1-r)*tree.discountTrunc q g r n (x+q l))=
      (1-r)*(tree.discountTrunc q g r (n+m) (x+q l)-tree.discountTrunc q g r n (x+q l)) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hr'),pow_succ]
    exact (mul_le_mul_of_nonneg_left (ih (x+q l)) (sub_nonneg.mpr hr')).trans_eq (by ring)

theorem discount_tendsto (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {r M : ℝ}
    (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M) (x : X) :
    Tendsto (fun n : ℕ => tree.discountTrunc q g r n x) atTop (𝓝 (tree.discountValue q g r x)) := by
  have ht : Tendsto (fun n : ℕ => (1-r)^n*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).mul_const M
  have hc : CauchySeq (fun n => tree.discountTrunc q g r n x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 ε hε)
    refine ⟨N,fun n hn m hm => ?_⟩
    rcases le_total n m with hnm|hmn
    · rw [Real.dist_eq,abs_sub_comm,← Nat.add_sub_of_le hnm]
      exact (tree.discountTrunc_tail q g hr.le hr' hM hg n (m-n) x).trans_lt (hN n hn)
    · rw [Real.dist_eq,← Nat.add_sub_of_le hmn]
      exact (tree.discountTrunc_tail q g hr.le hr' hM hg m (n-m) x).trans_lt (hN m hm)
  unfold discountValue
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

theorem discountValue_tail (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {r M : ℝ}
    (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M) (n : ℕ) (x : X) :
    |tree.discountValue q g r x-tree.discountTrunc q g r n x|≤(1-r)^n*M := by
  apply le_of_tendsto ((tree.discount_tendsto q g hr hr' hM hg x).sub_const _).abs
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Nat.add_sub_of_le hm]
  exact tree.discountTrunc_tail q g hr.le hr' hM hg n (m-n) x

theorem discountValue_bound (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {r M : ℝ}
    (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M) (x : X) :
    |tree.discountValue q g r x|≤M :=
  le_of_tendsto (tree.discount_tendsto q g hr hr' hM hg x).abs
    (Eventually.of_forall fun n => tree.discountTrunc_bound q g hr.le hr' hM hg n x)

theorem discountValue_fixed (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {r M : ℝ}
    (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M) (x : X) :
    tree.value (fun l => r*g x l+(1-r)*tree.discountValue q g r (x+q l))=
      tree.discountValue q g r x := by
  let V := tree.value (fun l => r*g x l+(1-r)*tree.discountValue q g r (x+q l))
  have ht : Tendsto (fun n : ℕ => 2*((1-r)^(n+1)*M)) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith : 1-r<1)
    convert ((hp.mul_const ((1-r)*M)).const_mul 2) using 1
    · funext n; rw [pow_succ]; ring
    · simp
  have hb (n : ℕ) : |V-tree.discountValue q g r x|≤2*((1-r)^(n+1)*M) := by
    let f := fun l => r*g x l+(1-r)*tree.discountTrunc q g r n (x+q l)
    have he : tree.value f=tree.discountTrunc q g r (n+1) x := rfl
    have hi : |V-tree.value f|≤(1-r)*((1-r)^n*M) := by
      apply tree.value_abs_sub_le
      intro l
      dsimp [f]
      rw [show r*g x l+(1-r)*tree.discountValue q g r (x+q l)-
        (r*g x l+(1-r)*tree.discountTrunc q g r n (x+q l))=
        (1-r)*(tree.discountValue q g r (x+q l)-tree.discountTrunc q g r n (x+q l)) by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hr')]
      exact mul_le_mul_of_nonneg_left (tree.discountValue_tail q g hr hr' hM hg n _) (sub_nonneg.mpr hr')
    rw [he] at hi
    have hlast := tree.discountValue_tail q g hr hr' hM hg (n+1) x
    rw [abs_sub_comm] at hlast
    have htri := abs_add_le (V-tree.discountTrunc q g r (n+1) x)
      (tree.discountTrunc q g r (n+1) x-tree.discountValue q g r x)
    rw [sub_add_sub_cancel] at htri
    rw [pow_succ] at hlast ⊢
    linarith only [hi,hlast,htri]
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

theorem discountValue_unique (tree : TurnTree A) (q : A→X) (g : X→A→ℝ) {r M K : ℝ}
    (hr : 0<r) (hr' : r≤1) (hM : 0≤M) (hg : ∀ x l, |g x l|≤M)
    (f : X→ℝ) (hf : ∀ x, |f x|≤K)
    (hfix : ∀ x, tree.value (fun l => r*g x l+(1-r)*f (x+q l))=f x) :
    f=tree.discountValue q g r := by
  have hb (n : ℕ) (x : X) : |f x-tree.discountTrunc q g r n x|≤(1-r)^n*K := by
    induction n generalizing x with
    | zero => simpa [discountTrunc,weightedValue] using hf x
    | succ n ih =>
      rw [← hfix x]
      apply tree.value_abs_sub_le
      intro l
      rw [show r*g x l+(1-r)*f (x+q l)-
        (r*g x l+(1-r)*tree.weightedValue q g r (1-r) n (x+q l))=
        (1-r)*(f (x+q l)-tree.weightedValue q g r (1-r) n (x+q l)) by ring,
        abs_mul,abs_of_nonneg (sub_nonneg.mpr hr'),pow_succ]
      exact (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hr')).trans_eq (by ring)
  funext x
  have ht : Tendsto (fun n : ℕ => (1-r)^n*K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith)).mul_const K
  have hl := ((tendsto_const_nhds (x:=f x)).sub (tree.discount_tendsto q g hr hr' hM hg x)).abs
  have hz := le_of_tendsto_of_tendsto' hl ht (fun n => hb n x)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end TurnTree
end
end FiniteRange.Games
