import FiniteRange.Games.CubeCores
import Mathlib.Data.Fintype.BigOperators

/-! O2: among all translations of a cube tiling of side l, a given
site lies in a deleted layer for at most d*w*l^(d-1) translations. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

theorem shiftedResidue_injective (l : ℕ) (hl : 0<l) (x : ℤ) :
    Function.Injective (fun a : Fin l => (x+(a:ℕ))%(l:ℤ)) := by
  intro a b he
  apply Fin.ext
  have h₁ : (0:ℤ)≤(a:ℕ) := Int.natCast_nonneg _
  have h₂ : ((a:ℕ):ℤ)<l := by exact_mod_cast a.isLt
  have h₃ : (0:ℤ)≤(b:ℕ) := Int.natCast_nonneg _
  have h₄ : ((b:ℕ):ℤ)<l := by exact_mod_cast b.isLt
  have h : (((a:ℕ):ℤ)-((b:ℕ):ℤ))%(l:ℤ)=0 := by
    have h := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he
    rwa [show x+((a:ℕ):ℤ)-(x+((b:ℕ):ℤ))=((a:ℕ):ℤ)-((b:ℕ):ℤ) by ring] at h
  by_cases hab : a.val≥b.val
  · rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
    omega
  · have h' := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he.symm
    rw [show x+((b:ℕ):ℤ)-(x+((a:ℕ):ℤ))=((b:ℕ):ℤ)-((a:ℕ):ℤ) by ring,
      Int.emod_eq_of_lt (by omega) (by omega)] at h'
    omega

theorem badResidue_card (l w : ℕ) (hl : 0<l) (hw : w≤l) (x : ℤ) :
    (Finset.univ.filter (fun a : Fin l => (l:ℤ)-w≤(x+(a:ℕ))%(l:ℤ))).card≤w := by
  classical
  let S := Finset.univ.filter (fun a : Fin l => (l:ℤ)-w≤(x+(a:ℕ))%(l:ℤ))
  let f : ↥S → Fin w := fun a => ⟨((x+((a.val:ℕ):ℤ))%(l:ℤ)-((l:ℤ)-w)).toNat,by
    have ha := (Finset.mem_filter.mp a.property).2
    have hlt := Int.emod_lt_of_pos (x+((a.val:ℕ):ℤ)) (by exact_mod_cast hl : (0:ℤ)<l)
    omega⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply shiftedResidue_injective l hl x
    have h₁ := (Finset.mem_filter.mp a.property).2
    have h₂ := (Finset.mem_filter.mp b.property).2
    have h := congrArg Fin.val he
    change ((x+((a.val:ℕ):ℤ))%(l:ℤ)-((l:ℤ)-w)).toNat=
      ((x+((b.val:ℕ):ℤ))%(l:ℤ)-((l:ℤ)-w)).toNat at h
    change (x+((a.val:ℕ):ℤ))%(l:ℤ)=(x+((b.val:ℕ):ℤ))%(l:ℤ)
    change (l:ℤ)-w≤(x+((a.val:ℕ):ℤ))%(l:ℤ) at h₁
    change (l:ℤ)-w≤(x+((b.val:ℕ):ℤ))%(l:ℤ) at h₂
    omega
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fin] at h
  exact h

theorem badPhase_coordinate_card (l w : ℕ) (hl : 0<l) (hw : w≤l) (x : Site d) (i : Fin d) :
    (Finset.univ.filter (fun s : Fin d → Fin l => (l:ℤ)-w≤cubeResidue l s x i)).card≤w*l^(d-1) := by
  classical
  let S := Finset.univ.filter (fun a : Fin l => (l:ℤ)-w≤(x i+(a:ℕ))%(l:ℤ))
  let T : Fin d → Finset (Fin l) := fun j => if j=i then S else Finset.univ
  have he : Finset.univ.filter (fun s : Fin d → Fin l => (l:ℤ)-w≤cubeResidue l s x i)=
      Fintype.piFinset T := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro hs j
      by_cases hj : j=i
      · subst j; simpa [T,S,cubeResidue] using hs
      · simp [T,hj]
    · intro hs
      simpa [T,S,cubeResidue] using hs i
  rw [he,Fintype.card_piFinset]
  have hprod : ∏ j : Fin d, (T j).card=S.card*l^(d-1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [T,if_pos]
    congr 1
    have he' : ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, (T j).card=
        ∏ _j ∈ (Finset.univ : Finset (Fin d)).erase i, l := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [T,(Finset.mem_erase.mp hj).1]
    rw [he',Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
  rw [hprod]
  exact Nat.mul_le_mul_right _ (badResidue_card l w hl hw (x i))

theorem badPhase_card (l w : ℕ) (hl : 0<l) (hw : w≤l) (x : Site d) :
    (Finset.univ.filter (fun s : Fin d → Fin l => ¬inCubeCore l w s x)).card≤ d*w*l^(d-1) := by
  classical
  let A := Finset.univ.filter (fun s : Fin d → Fin l => ¬inCubeCore l w s x)
  let B (i : Fin d) := Finset.univ.filter (fun s : Fin d → Fin l => (l:ℤ)-w≤cubeResidue l s x i)
  have hsub : A⊆Finset.univ.biUnion B := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    dsimp [inCubeCore] at hs'
    push Not at hs'
    obtain ⟨i,hi⟩ := hs'
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin d, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin d, w*l^(d-1) := Finset.sum_le_sum (fun i _ => badPhase_coordinate_card l w hl hw x i)
    _ = _ := by simp [Nat.mul_assoc]

end
end FiniteRange.Games
