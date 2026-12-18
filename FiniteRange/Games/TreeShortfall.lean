import FiniteRange.Games.TreePaths
import FiniteRange.Games.TreeProgress

/-! O4: all retained contingent plans have exponentially small
shortfall probability over a whole fixed block, before conditioning
on whether an interruption occurs. -/

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A B : Type*}

theorem cooperate_bind (tree : TurnTree A) (next : A→TurnTree B) (f : B→ℝ) :
    (tree.bind next).cooperate f=tree.cooperate (fun a => (next a).cooperate f) := by
  induction tree with
  | leaf l => rfl
  | maxChoice n child ih => simp only [bind,cooperate,ih]
  | minChoice n child ih => simp only [bind,cooperate,ih]
  | chance n w hw mass child ih => simp only [bind,cooperate,ih]

theorem cooperate_map (tree : TurnTree A) (g : A→B) (f : B→ℝ) : (tree.map g).cooperate f=tree.cooperate (f ∘ g) :=
  tree.cooperate_bind (fun a => .leaf (g a)) f

theorem pathTree_exp (tree : TurnTree A) (f : A→ℝ) (t : ℝ) (n : ℕ) :
    (tree.pathTree n).cooperate (fun w => Real.exp (-t*(w.map f).sum))=
      (tree.cooperate (fun a => Real.exp (-t*f a)))^n := by
  induction n with
  | zero => simp [pathTree,cooperate]
  | succ n ih =>
    rw [pathTree,cooperate_bind]
    have h (a : A) : ((tree.pathTree n).map (List.cons a)).cooperate (fun w => Real.exp (-t*(w.map f).sum))=
        Real.exp (-t*f a)*(tree.cooperate (fun a => Real.exp (-t*f a)))^n := by
      rw [cooperate_map]
      have he : ((fun w => Real.exp (-t*(w.map f).sum)) ∘ List.cons a)=
          fun w => Real.exp (-t*f a)*Real.exp (-t*(w.map f).sum) := by
        funext w
        simp only [Function.comp_def,List.map_cons,List.sum_cons]
        rw [mul_add,Real.exp_add]
      rw [he]
      have h := (tree.pathTree n).cooperate_affine (fun w => Real.exp (-t*(w.map f).sum)) (Real.exp (-t*f a)) 0 (Real.exp_pos _).le
      rw [ih] at h
      simpa using h
    simp_rw [h]
    have hnon : 0≤tree.cooperate (fun a => Real.exp (-t*f a)) := by
      have h := tree.cooperate_mono (f := fun _ => 0) (g := fun a => Real.exp (-t*f a)) (fun _ => (Real.exp_pos _).le)
      rwa [tree.cooperate_const] at h
    have h := tree.cooperate_affine (fun a => Real.exp (-t*f a)) ((tree.cooperate (fun a => Real.exp (-t*f a)))^n) 0 (pow_nonneg hnon n)
    have he : (fun a => Real.exp (-t*f a)*(tree.cooperate (fun a => Real.exp (-t*f a)))^n)=
        fun a => (tree.cooperate (fun a => Real.exp (-t*f a)))^n*Real.exp (-t*f a)+0 := by
      funext a; ring
    rw [he,h,pow_succ,add_zero]

theorem pathTree_shortfall (tree : TurnTree A) (height : A→ℝ) {a B : ℝ} (ha : 0<a) (hB : 0<B)
    (hbound : ∀ l, |height l|≤B)
    (hgain : ∀ p : MaxTurnPlan tree, ∀ q : MinTurnPlan tree, a≤tree.planValue height p q) :
    ∃ b c : ℝ, 0<b∧0<c∧∀ n : ℕ,
      (tree.pathTree n).cooperate (fun w => if (w.map height).sum<b*n then 1 else 0)≤Real.exp (-c*n) := by
  obtain ⟨t,r,ht,hr,hr',hcontract⟩ := tree.positive_progress_mgf height ha hB hbound hgain
  let c := -(Real.log r)/2
  let b := c/t
  have hc : 0<c := by dsimp [c]; have h := Real.log_neg hr hr'; linarith
  have hb : 0<b := div_pos hc ht
  refine ⟨b,c,hb,hc,fun n => ?_⟩
  have hpt (w : List A) : (if (w.map height).sum<b*n then (1:ℝ) else 0)≤
      Real.exp (t*b*n)*Real.exp (-t*(w.map height).sum) := by
    split
    · rename_i hh
      rw [← Real.exp_add,← Real.exp_zero,Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hh.le ht.le]
    · positivity
  apply ((tree.pathTree n).cooperate_mono hpt).trans
  have hav := (tree.pathTree n).cooperate_affine (fun w => Real.exp (-t*(w.map height).sum))
    (Real.exp (t*b*n)) 0 (Real.exp_pos _).le
  simp only [add_zero] at hav
  rw [hav,pathTree_exp]
  have hnon : 0≤tree.cooperate (fun a => Real.exp (-t*height a)) := by
    have h := tree.cooperate_mono (f := fun _ => 0) (g := fun a => Real.exp (-t*height a)) (fun _ => (Real.exp_pos _).le)
    rwa [tree.cooperate_const] at h
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hcontract n) (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_log hr,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  have hbc : t*b=c := by dsimp [b]; field_simp
  rw [hbc]
  dsimp [c]
  ring

end TurnTree
end
end FiniteRange.Games
