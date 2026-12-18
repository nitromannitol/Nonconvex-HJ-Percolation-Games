import FiniteRange.Games.CubePhases
import FiniteRange.Games.CoreDeletion

/-! O2: averaging cube deletions over their finitely many phases
preserves a simple maximizing path up to B*d*w/l per turn. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {A : Type*} [Fintype A] [Nonempty A]

def cubeMasked (l w : ℕ) (s : Fin d → Fin l) (g : Site d → A → ℝ) :
    Site d → A → ℝ := fun x i => if inCubeCore l w s x then g x i else 0

theorem cubeMasked_bounds (l w : ℕ) (s : Fin d → Fin l) (g : Site d → A → ℝ)
    {B : ℝ} (hB : 0≤B) (hg : ∀ x i, 0≤g x i∧g x i≤B) (x : Site d) (i : A) :
    0≤cubeMasked l w s g x i ∧ cubeMasked l w s g x i≤g x i ∧ cubeMasked l w s g x i≤B := by
  unfold cubeMasked
  split
  · exact ⟨(hg x i).1,le_rfl,(hg x i).2⟩
  · exact ⟨le_rfl,(hg x i).1,hB⟩

theorem pathReward_cube_loss_sum (q : A → Site d) (g : Site d → A → ℝ) {B : ℝ}
    (hB : 0≤B) (hg : ∀ x i, 0≤g x i∧g x i≤B) (c : ℝ)
    (l w : ℕ) (hl : 0<l) (hw : w≤l) (x : Site d) (v : List A) :
    (∑ s : Fin d → Fin l, (pathReward q (fun y a => g y a-c) x v-
      pathReward q (fun y a => cubeMasked l w s g y a-c) x v))≤
      B*((d*w*l^(d-1):ℕ):ℝ)*v.length := by
  classical
  induction v generalizing x with
  | nil => simp [pathReward]
  | cons i v ih =>
    have he (s : Fin d → Fin l) :
        pathReward q (fun y a => g y a-c) x (i::v)-
          pathReward q (fun y a => cubeMasked l w s g y a-c) x (i::v) =
        (g x i-cubeMasked l w s g x i)+
          (pathReward q (fun y a => g y a-c) (x+q i) v-
            pathReward q (fun y a => cubeMasked l w s g y a-c) (x+q i) v) := by
      simp only [pathReward]; ring
    simp_rw [he,Finset.sum_add_distrib]
    have hsite : (∑ s : Fin d → Fin l, (g x i-cubeMasked l w s g x i))≤B*((d*w*l^(d-1):ℕ):ℝ) := by
      have h (s : Fin d → Fin l) : g x i-cubeMasked l w s g x i≤
          if ¬inCubeCore l w s x then B else 0 := by
        by_cases hs : inCubeCore l w s x
        · simp [cubeMasked,hs]
        · simpa [cubeMasked,hs] using (hg x i).2
      apply (Finset.sum_le_sum (fun s _ => h s)).trans
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hc : (((Finset.univ.filter (fun s : Fin d → Fin l => ¬inCubeCore l w s x)).card:ℕ):ℝ)
          ≤((d*w*l^(d-1):ℕ):ℝ) := by exact_mod_cast badPhase_card l w hl hw x
      nlinarith [mul_le_mul_of_nonneg_right hc hB]
    simp only [List.length_cons,Nat.cast_succ]
    linarith [ih (x+q i)]

theorem cubeMasked_simpleValue_le (q : A → Site d) (g : Site d → A → ℝ) {B : ℝ}
    (hB : 0≤B) (hg : ∀ x i, 0≤g x i∧g x i≤B) (c : ℝ)
    (l w : ℕ) (s : Fin d → Fin l) (x : Site d) (n : ℕ) :
    simpleValue q (fun y a => cubeMasked l w s g y a-c) x n≤
      simpleValue q (fun y a => g y a-c) x n := by
  obtain ⟨v,hv,hnd,he⟩ := simpleValue_attained q (fun y a => cubeMasked l w s g y a-c) x n
  rw [← he]
  have hpath (z : Site d) (v : List A) :
      pathReward q (fun y a => cubeMasked l w s g y a-c) z v≤
      pathReward q (fun y a => g y a-c) z v := by
    induction v generalizing z with
    | nil => rfl
    | cons i v ih =>
      simp only [pathReward]
      exact add_le_add (sub_le_sub_right (cubeMasked_bounds l w s g hB hg z i).2.1 c) (ih _)
  exact (hpath x v).trans (pathReward_le_simpleValue _ _ _ _ _ hv hnd)

theorem cubeMasked_some_phase (q : A → Site d) (g : Site d → A → ℝ) {B : ℝ}
    (hB : 0≤B) (hg : ∀ x i, 0≤g x i∧g x i≤B) (c : ℝ)
    (hd : 0<d) (l w : ℕ) (hl : 0<l) (hw : w≤l) (x : Site d) (n : ℕ) :
    ∃ s : Fin d → Fin l, simpleValue q (fun y a => g y a-c) x n-
      simpleValue q (fun y a => cubeMasked l w s g y a-c) x n≤
        B*d*w/l*n := by
  classical
  letI : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  obtain ⟨v,hv,hnd,he⟩ := simpleValue_attained q (fun y a => g y a-c) x n
  let f (s : Fin d → Fin l) := pathReward q (fun y a => g y a-c) x v-
    pathReward q (fun y a => cubeMasked l w s g y a-c) x v
  let s := argmin f
  have hmean := pathReward_cube_loss_sum q g hB hg c l w hl hw x v
  change ∑ s, f s≤_ at hmean
  have hlo : (l^d:ℕ)*f s≤∑ s', f s' := by
    have h := Finset.sum_le_sum (fun s' (_ : s'∈(Finset.univ : Finset (Fin d → Fin l))) =>
      show f s≤f s' from argmin_le f s')
    simpa [Fintype.card_fun] using h
  have hL : 0<(l:ℝ) := by exact_mod_cast hl
  have hld : 0<(l:ℝ)^d := by positivity
  have hn : (v.length:ℝ)≤n := by exact_mod_cast hv
  have hf : f s≤B*d*w/l*n := by
    apply (le_of_mul_le_mul_left ?_ hld)
    have he' : (l:ℝ)^d*(B*d*w/l*n)=B*((d*w*l^(d-1):ℕ):ℝ)*n := by
      have hpow : (l:ℝ)^d=(l:ℝ)^(d-1)*l := by nth_rw 1 [show d=(d-1)+1 by omega]; exact pow_succ _ _
      rw [hpow]
      push_cast
      field_simp
    rw [he']
    have hh := hlo.trans hmean
    push_cast at hh
    push_cast
    exact hh.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  refine ⟨s,?_⟩
  rw [← he]
  exact (sub_le_sub_left (pathReward_le_simpleValue _ _ _ _ _ hv hnd) _).trans hf

end
end FiniteRange.Games
