import FiniteRange.Games.TreeBandVisits
import FiniteRange.Games.RandomField

/-! O1: actual finite-horizon values for an observed turn tree, with
boundedness, measurability and interval locality. -/

open MeasureTheory
open scoped Classical

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {X A Ω : Type*} [AddCommGroup X] [MeasurableSpace Ω]

def total (tree : TurnTree A) (q : A → X) (g : X → A → ℝ) : ℕ → X → ℝ
  | 0,_ => 0
  | n+1,x => tree.value (fun a => g x a+total tree q g n (x+q a))

theorem value_const (tree : TurnTree A) (c : ℝ) : tree.value (fun _ => c)=c := by
  simpa using tree.value_affine (fun _ => 0) 0 c le_rfl

theorem total_bound (tree : TurnTree A) (q : A → X) (g : X → A → ℝ) {M : ℝ}
    (hg : ∀ x a, |g x a|≤M) (n : ℕ) (x : X) : |tree.total q g n x|≤M*n := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    apply abs_le.mpr
    have hl : -(M*(n+1:ℕ))≤tree.total q g (n+1) x := by
      rw [← tree.value_const (-(M*(n+1:ℕ)))]
      apply tree.value_mono
      intro a
      push_cast
      linarith [(abs_le.mp (hg x a)).1,(abs_le.mp (ih (x+q a))).1]
    have hu : tree.total q g (n+1) x≤M*(n+1:ℕ) := by
      rw [← tree.value_const (M*(n+1:ℕ))]
      apply tree.value_mono
      intro a
      push_cast
      linarith [(abs_le.mp (hg x a)).2,(abs_le.mp (ih (x+q a))).2]
    exact ⟨hl,hu⟩

theorem value_measurable (tree : TurnTree A) (F : A → Ω → ℝ) (hm : ∀ a, Measurable (F a)) :
    Measurable (fun ω => tree.value (fun a => F a ω)) := by
  induction tree with
  | leaf a => exact hm a
  | maxChoice n child ih => exact measurable_finiteMax ih
  | minChoice n child ih => exact measurable_finiteMin ih
  | chance n w hw mass child ih =>
    apply Finset.measurable_sum
    intro i _
    exact measurable_const.mul (ih i)

theorem total_measurable (tree : TurnTree A) (q : A → X) (g : Ω → X → A → ℝ)
    (hg : Measurable g) (n : ℕ) (x : X) : Measurable (fun ω => tree.total q (g ω) n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    apply value_measurable
    intro a
    exact ((measurable_pi_apply a).comp ((measurable_pi_apply x).comp hg)).add (ih (x+q a))

theorem total_height_local (tree : TurnTree A) (q : A → X) (g g' : X → A → ℝ)
    (height : X →+ ℤ) {U : ℕ} (hjump : ∀ a, |height (q a)|≤U)
    (n : ℕ) (x : X)
    (hpay : ∀ y, |height y-height x|≤U*n → ∀ a, g y a=g' y a) :
    tree.total q g n x=tree.total q g' n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [total]
    congr 1
    funext a
    rw [hpay x (by simp) a]
    rw [ih (x+q a)]
    intro y hy b
    apply hpay y _ b
    have htri := abs_add_le (height y-height (x+q a)) (height (x+q a)-height x)
    rw [sub_add_sub_cancel,map_add,add_sub_cancel_left] at htri
    have hj := hjump a
    rw [map_add] at hy
    push_cast
    rw [mul_add, mul_one]
    linarith

theorem total_translate (tree : TurnTree A) (q : A → X) (g : X → A → ℝ) (z : X) (n : ℕ) (x : X) :
    tree.total q (fun y => g (y+z)) n x=tree.total q g n (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    congr 1
    funext a
    rw [show x+q a+z=x+z+q a by abel]

theorem total_difference_visit (tree : TurnTree A) (q : A → X) (g g' : X → A → ℝ)
    (band : X → Prop) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ x a, |g x a-g' x a|≤(if band x then M else 0)) (n : ℕ) (x : X) :
    |tree.total q g n x-tree.total q g' n x|≤M*tree.visitTotal q band n x := by
  classical
  induction n generalizing x with
  | zero => simp [total,visitTotal]
  | succ n ih =>
    let f := fun a => g x a+tree.total q g n (x+q a)
    let f' := fun a => g' x a+tree.total q g' n (x+q a)
    let C := fun a => (if band x then M else 0)+M*tree.visitTotal q band n (x+q a)
    have hdiff (a : A) : |f a-f' a|≤C a := by
      dsimp [f,f',C]
      rw [show g x a+tree.total q g n (x+q a)-(g' x a+tree.total q g' n (x+q a))=
        (g x a-g' x a)+(tree.total q g n (x+q a)-tree.total q g' n (x+q a)) by ring]
      exact (abs_add_le _ _).trans (add_le_add (hpay x a) (ih (x+q a)))
    have hlo := tree.value_difference_le_cooperate f' f C (fun a => by linarith [(abs_le.mp (hdiff a)).1])
    have hhi := tree.value_difference_le_cooperate f f' C (fun a => (abs_le.mp (hdiff a)).2)
    have hC : tree.cooperate C=M*tree.visitTotal q band (n+1) x := by
      have he : C=fun a => M*tree.visitTotal q band n (x+q a)+(if band x then M else 0) := by
        funext a; dsimp [C]; ring
      rw [he,tree.cooperate_affine _ M _ hM]
      change _=M*((if band x then 1 else 0)+tree.cooperateStep q (tree.visitTotal q band n) x)
      unfold cooperateStep
      split <;> ring
    rw [hC] at hlo hhi
    change |tree.value f-tree.value f'|≤_
    exact abs_le.mpr ⟨by linarith only [hlo],hhi⟩

end TurnTree
end
end FiniteRange.Games
