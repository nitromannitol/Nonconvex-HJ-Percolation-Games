import FiniteRange.Games.TreeProgress
import Mathlib.Analysis.SpecificLimits.Basic

/-! O1: the cooperative expected visit count to any fixed-height band
is uniformly bounded at every horizon and start. Inside the band,
exponential contraction bounds the sum of return probabilities. Outside
the band, the dynamic program propagates the same uniform bound. -/

open scoped Classical
namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {L X : Type*} [AddCommGroup X]

def cooperateStep (tree : TurnTree L) (q : L → X) (f : X → ℝ) (x : X) : ℝ :=
  tree.cooperate (fun a => f (x+q a))

def visitTotal (tree : TurnTree L) (q : L → X) (band : X → Prop) : ℕ → X → ℝ
  | 0,_ => 0
  | n+1,x => (if band x then 1 else 0)+tree.cooperateStep q (visitTotal tree q band n) x

theorem cooperateStep_mono (tree : TurnTree L) (q : L → X) {f g : X → ℝ} (h : ∀ x, f x≤g x) (x : X) :
    tree.cooperateStep q f x≤tree.cooperateStep q g x := tree.cooperate_mono fun a => h (x+q a)

theorem cooperateStep_mul (tree : TurnTree L) (q : L → X) (f : X → ℝ)
    (c : ℝ) (hc : 0≤c) (x : X) :
    tree.cooperateStep q (fun y => c*f y) x=c*tree.cooperateStep q f x := by
  simpa [cooperateStep] using tree.cooperate_affine (fun a => f (x+q a)) c 0 hc

theorem cooperateStep_sum_le (tree : TurnTree L) (q : L → X) (F : ℕ → X → ℝ) (n : ℕ) (x : X) :
    tree.cooperateStep q (fun y => ∑ k∈Finset.range n,F k y) x≤
      ∑ k∈Finset.range n, tree.cooperateStep q (F k) x := by
  induction n with
  | zero => simpa [cooperateStep] using (tree.cooperate_const 0).le
  | succ n ih =>
    simp only [Finset.sum_range_succ,cooperateStep]
    exact (tree.cooperate_add_le (fun a => ∑ k∈Finset.range n,F k (x+q a)) (fun a => F n (x+q a))).trans
      (add_le_add_left ih _)

theorem visitTotal_le_sum (tree : TurnTree L) (q : L → X) (band : X → Prop) (n : ℕ) (x : X) :
    tree.visitTotal q band n x≤∑ k∈Finset.range n,
      (tree.cooperateStep q)^[k] (fun y => if band y then 1 else 0) x := by
  classical
  induction n generalizing x with
  | zero => simp [visitTotal]
  | succ n ih =>
    let f := fun y : X => if band y then (1:ℝ) else 0
    have h := tree.cooperateStep_mono q ih x
    have h' := tree.cooperateStep_sum_le q (fun k => (tree.cooperateStep q)^[k] f) n x
    change f x+tree.cooperateStep q (tree.visitTotal q band n) x≤_
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero_apply,Function.iterate_succ_apply']
    change f x+tree.cooperateStep q (tree.visitTotal q band n) x≤
      (∑ k∈Finset.range n,tree.cooperateStep q ((tree.cooperateStep q)^[k] f) x)+f x
    linarith

theorem bandVisit_contraction (tree : TurnTree L) (q : L → X) (height : X →+ ℝ)
    {t r : ℝ} (ht : 0<t) (hr : 0≤r)
    (hcontract : tree.cooperate (fun a => Real.exp (-t*height (q a)))≤r)
    (z : X) (band : X → Prop) (W : ℝ)
    (hband : ∀ x, band x → height x-height z≤W) (n : ℕ) (x : X) :
    (tree.cooperateStep q)^[n] (fun y => if band y then 1 else 0) x≤
      Real.exp (t*W)*r^n*Real.exp (-t*(height x-height z)) := by
  classical
  induction n generalizing x with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero,mul_one]
    split
    · rename_i hx
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (hband x hx) ht.le]
    · positivity
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply (tree.cooperateStep_mono q ih x).trans
    have he (a : L) : Real.exp (t*W)*r^n*Real.exp (-t*(height (x+q a)-height z))=
        (Real.exp (t*W)*r^n*Real.exp (-t*(height x-height z)))*Real.exp (-t*height (q a)) := by
      rw [map_add,show -t*(height x+height (q a)-height z)= -t*(height x-height z)+(-t*height (q a)) by ring,
        Real.exp_add]
      ring
    unfold cooperateStep
    simp_rw [he]
    have hnon : 0≤Real.exp (t*W)*r^n*Real.exp (-t*(height x-height z)) := by positivity
    rw [show tree.cooperate (fun a => (Real.exp (t*W)*r^n*Real.exp (-t*(height x-height z)))*Real.exp (-t*height (q a)))=
        (Real.exp (t*W)*r^n*Real.exp (-t*(height x-height z)))*tree.cooperate (fun a => Real.exp (-t*height (q a))) by
          simpa using tree.cooperate_affine (fun a => Real.exp (-t*height (q a))) _ 0 hnon]
    exact (mul_le_mul_of_nonneg_left hcontract hnon).trans_eq (by rw [pow_succ]; ring)

theorem bandVisit_uniform (tree : TurnTree L) (q : L → X) (height : X →+ ℝ)
    {t r : ℝ} (ht : 0<t) (hr : 0≤r) (hr' : r<1)
    (hcontract : tree.cooperate (fun a => Real.exp (-t*height (q a)))≤r)
    (band : X → Prop) (W : ℝ) (hband : ∀ x y, band x → band y → height x-height y≤W) :
    ∀ n : ℕ, ∀ x : X, tree.visitTotal q band n x≤Real.exp (t*W)/(1-r) := by
  classical
  let C := Real.exp (t*W)/(1-r)
  have hC : 0≤C := by dsimp [C]; positivity
  have hinside (n : ℕ) (x : X) (hx : band x) : tree.visitTotal q band n x≤C := by
    apply (tree.visitTotal_le_sum q band n x).trans
    have h (k : ℕ) : (tree.cooperateStep q)^[k] (fun y => if band y then (1:ℝ) else 0) x≤
      Real.exp (t*W)*r^k := by
      simpa using tree.bandVisit_contraction q height ht hr hcontract x band W
        (fun y hy => hband y x hy hx) k x
    apply (Finset.sum_le_sum (fun k _ => h k)).trans
    rw [← Finset.mul_sum]
    have hs := (summable_geometric_of_lt_one hr hr').sum_le_tsum (Finset.range n) (fun k _ => pow_nonneg hr k)
    rw [tsum_geometric_of_lt_one hr hr'] at hs
    exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq (by dsimp [C]; ring)
  intro n
  induction n with
  | zero => intro x; exact hC
  | succ n ih =>
    intro x
    by_cases hx : band x
    · exact hinside _ x hx
    · change (if band x then (1:ℝ) else 0)+tree.cooperateStep q (tree.visitTotal q band n) x≤C
      rw [if_neg hx,zero_add]
      exact (tree.cooperateStep_mono q ih x).trans_eq (tree.cooperate_const C)

end TurnTree
end
end FiniteRange.Games
