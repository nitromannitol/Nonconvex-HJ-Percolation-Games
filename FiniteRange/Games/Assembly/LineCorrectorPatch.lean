import FiniteRange.Games.Affine
import Mathlib.Data.Int.Interval

/-! L9 corrector comparison: the lower-drift case contradicts a failed
left strip by a finite minimum; the upper-drift case patches the
corrector into the original heights with a one-turn comparison. -/
namespace FiniteRange.Games
noncomputable section
namespace Game

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- One-turn dual comparison needs only the actual successor entries. -/
theorem S_successor_le (G : Game ℤ I J) (rule : Rule) {f g : ℤ → ℝ} (x : ℤ)
    (h : ∀ i j, f (G.next x i j) ≤ g (G.next x i j)) : G.S rule f x ≤ G.S rule g x := by
  unfold S T bellman
  apply neg_le_neg
  apply matrixValue_mono
  intro i j
  simp only [one_mul]
  linarith [h i j]

theorem S_add_const (G : Game ℤ I J) (rule : Rule) (f : ℤ → ℝ) (c : ℝ) (x : ℤ) :
    G.S rule (fun y => f y+c) x=G.S rule f x+c := by
  simpa only [Function.iterate_one] using G.S_iterate_add_const rule f c 1 x

/-- If μ≤b, a failing boundary strip is impossible. Shift the steep
super-corrector to be zero at the marked center and minimize the
difference. The true game comparison is local at that minimizing site. -/
theorem corrector_strip_contradiction (G : Game ℤ I J) (rule : Rule) (W Φ : ℤ → ℝ)
    {D t : ℤ} (hD : 0 ≤ D) (ht : D≤t)
    (hmove : ∀ x i j, |G.next x i j-x|≤D) {b c R : ℝ} (hbc : b<c)
    (hW : ∀ x, 0≤W x) (hW0 : W 0=0) (hΦ0 : 0<Φ 0)
    (hΦpos : ∀ x, 0<x → Φ x<Φ 0)
    (hleft : ∀ x, -t≤x → x< -t+D → Φ x<W x)
    (hΦbound : ∀ x, -t≤x → x≤0 → Φ x<R)
    (hcontact : ∀ x, -t≤x → x≤0 → W x<R → G.S rule W x ≤ W x-c)
    (hcorrect : ∀ x, Φ x-b ≤ G.S rule Φ x) : False := by
  let f := fun x => Φ x-Φ 0
  let L := Finset.Icc (-t) D
  have h0 : (0:ℤ) ∈ L := Finset.mem_Icc.mpr ⟨by omega,hD⟩
  obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image L (fun z => W z-f z) ⟨0,h0⟩
  have hx' := Finset.mem_Icc.mp hx
  have hmin0 : W x-f x ≤ 0 := by simpa [f,hW0] using hmin 0 h0
  have hleft' : -t+D≤x := by
    by_contra! h
    have hh := hleft x hx'.1 h
    dsimp [f] at hmin0
    linarith
  have hright' : x≤0 := by
    by_contra! h
    have hh := hΦpos x h
    dsimp [f] at hmin0
    linarith [hW x]
  have hsucc (i : I) (j : J) : G.next x i j ∈ L := by
    have hh := abs_le.mp (hmove x i j)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  let m := W x-Φ x
  have hcmp := G.S_successor_le rule (f := fun y => Φ y+m) (g := W) x (by
    intro i j
    have hh := hmin _ (hsucc i j)
    dsimp [f] at hh
    linarith)
  rw [G.S_add_const] at hcmp
  have hWx : W x<R := by dsimp [f] at hmin0; linarith [hΦbound x hx'.1 hright']
  have hh := hcontact x hx'.1 hright' hWx
  dsimp [m] at hcmp
  linarith [hcorrect x]

/-- Height extension at the lower side. -/
def patchedHeight (W Φ : ℤ → ℝ) (t k : ℤ) (x : ℤ) : ℝ :=
  if x< -t then Φ x else if x<k then min (W x) (Φ x) else W x

/-- If μ>b, the sub-corrector is patched to the left of k. Every
successor of the chosen branch lies below the corresponding original
height. Thus left sites have the reduced drift k₁, and on the right
the original one-turn bound persists wherever it applies. -/
theorem corrector_patch (G : Game ℤ I J) (rule : Rule) (W Φ : ℤ → ℝ)
    {D t k : ℤ} (hD : 0≤D) (hk : 0<k) (ht : D≤t)
    (hmove : ∀ x i j, |G.next x i j-x|≤D) {c k₁ : ℝ} (hc : k₁≤c)
    (hW : ∀ x, 0≤W x) (hΦ : ∀ x<k, 0≤Φ x)
    (hleft : ∀ x, -t≤x → x< -t+D → Φ x<W x)
    (hright : ∀ x, k≤x → x≤k+D → W x≤Φ x)
    (hcontact : ∀ x, -t≤x → x<k → W x≤Φ x → G.S rule W x≤W x-c)
    (hcorrect : ∀ x, G.S rule Φ x≤Φ x-k₁) :
    let H := patchedHeight W Φ t k
    (∀ x, 0≤H x) ∧ (∀ x≥k, H x=W x) ∧
    (∀ x<k, G.S rule H x≤H x-k₁) ∧
    ∀ x≥k, G.S rule H x≤G.S rule W x := by
  dsimp only
  let H := patchedHeight W Φ t k
  have hw : ∀ x≥-t, H x≤W x := by
    intro x hx
    simp only [H,patchedHeight,if_neg (not_lt_of_ge hx)]
    split_ifs
    · exact min_le_left _ _
    · rfl
  have hf : ∀ x≤k+D, H x≤Φ x := by
    intro x hx
    dsimp [H,patchedHeight]
    split_ifs with h₁ h₂
    · rfl
    · exact min_le_right _ _
    · exact hright x (le_of_not_gt h₂) hx
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    dsimp [H,patchedHeight]
    split_ifs with h₁ h₂
    · exact hΦ x (by omega)
    · exact le_min (hW x) (hΦ x h₂)
    · exact hW x
  · intro x hx
    simp [patchedHeight,show ¬ x< -t by omega,not_lt_of_ge hx]
  · intro x hx
    by_cases hbranch : -t≤x ∧ W x<Φ x
    · have hxL : -t+D≤x := by
        by_contra! h
        exact (hbranch.2.not_ge (hleft x hbranch.1 h).le).elim
      have he : H x=W x := by simp [H,patchedHeight,not_lt_of_ge hbranch.1,hx,min_eq_left hbranch.2.le]
      have hcmp := G.S_successor_le rule (f := H) (g := W) x (fun i j => hw _ (by
        have h := (abs_le.mp (hmove x i j)).1
        omega))
      change G.S rule H x ≤ H x-k₁
      rw [he]
      exact hcmp.trans ((hcontact x hbranch.1 hx hbranch.2.le).trans (by linarith))
    · have he : H x=Φ x := by
        by_cases hx' : x< -t
        · simp [H,patchedHeight,hx']
        · have hle : Φ x≤W x := le_of_not_gt (fun h => hbranch ⟨le_of_not_gt hx',h⟩)
          simp [H,patchedHeight,hx',hx,min_eq_right hle]
      have hcmp := G.S_successor_le rule (f := H) (g := Φ) x (fun i j => hf _ (by
        have h := (abs_le.mp (hmove x i j)).2
        omega))
      change G.S rule H x ≤ H x-k₁
      rw [he]
      exact hcmp.trans (hcorrect x)
  · intro x hx
    exact G.S_successor_le rule x (fun i j => hw _ (by
      have h := (abs_le.mp (hmove x i j)).1
      omega))

end Game
end
end FiniteRange.Games
