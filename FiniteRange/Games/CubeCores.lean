import FiniteRange.Games.MoveLattice
import Mathlib.Data.Fintype.Pi

/-! O2: delete the final w layers of every cube of integer side l.
Surviving boxes have at most l^d sites and any two distinct cores have
Euclidean distance at least w+1. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

def cubeIndex (l : ℕ) (shift : Fin d → Fin l) (x : Site d) : Site d :=
  fun i => (x i+(shift i:ℕ))/(l:ℤ)

def cubeResidue (l : ℕ) (shift : Fin d → Fin l) (x : Site d) : Site d :=
  fun i => (x i+(shift i:ℕ))%(l:ℤ)

def inCubeCore (l w : ℕ) (shift : Fin d → Fin l) (x : Site d) : Prop :=
  ∀ i, cubeResidue l shift x i<(l:ℤ)-w

def finiteCore (l w : ℕ) (shift : Fin d → Fin l) (S : Finset (Site d)) (k : Site d) : Finset (Site d) := by
  classical
  exact S.filter (fun x => inCubeCore l w shift x∧cubeIndex l shift x=k)

theorem cubeResidue_nonneg (l : ℕ) (hl : 0<l) (shift : Fin d → Fin l) (x : Site d) (i : Fin d) :
    0≤cubeResidue l shift x i := Int.emod_nonneg _ (by exact_mod_cast hl.ne')

theorem cubeResidue_lt (l : ℕ) (hl : 0<l) (shift : Fin d → Fin l) (x : Site d) (i : Fin d) :
    cubeResidue l shift x i<l := Int.emod_lt_of_pos _ (by exact_mod_cast hl)

theorem cubeIndex_residue (l : ℕ) (shift : Fin d → Fin l) (x : Site d) (i : Fin d) :
    cubeIndex l shift x i*l+cubeResidue l shift x i=x i+(shift i:ℕ) := by
  dsimp [cubeIndex,cubeResidue]
  rw [mul_comm,add_comm,Int.emod_add_mul_ediv]

theorem finiteCore_card (l w : ℕ) (hl : 0<l) (shift : Fin d → Fin l) (S : Finset (Site d)) (k : Site d) :
    (finiteCore l w shift S k).card≤l^d := by
  classical
  let F := fun x : ↥(finiteCore l w shift S k) => fun i : Fin d =>
    (⟨(cubeResidue l shift x i).toNat,by
      have hlo := cubeResidue_nonneg l hl shift x i
      have hhi := cubeResidue_lt l hl shift x i
      omega⟩:Fin l)
  have hinj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    funext i
    have hx := (Finset.mem_filter.mp x.property).2.2
    have hy := (Finset.mem_filter.mp y.property).2.2
    have he := congrArg (fun f => (f i).val) h
    have hlo := cubeResidue_nonneg l hl shift x i
    have hly := cubeResidue_nonneg l hl shift y i
    change (cubeResidue l shift x i).toNat=(cubeResidue l shift y i).toNat at he
    have hres : cubeResidue l shift x i=cubeResidue l shift y i := by omega
    have hxx := cubeIndex_residue l shift (x:Site d) i
    have hyy := cubeIndex_residue l shift (y:Site d) i
    rw [hx,hres] at hxx
    rw [hy] at hyy
    omega
  have h := Fintype.card_le_of_injective F hinj
  simpa [Fintype.card_fun] using h

theorem finiteCore_disjoint (l w : ℕ) (shift : Fin d → Fin l) (S : Finset (Site d)) :
    Pairwise (fun i j : Site d => Disjoint (finiteCore l w shift S i) (finiteCore l w shift S j)) := by
  classical
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hij ((Finset.mem_filter.mp hx).2.2.symm.trans (Finset.mem_filter.mp hy).2.2)

theorem finiteCore_separated (l w : ℕ) (hl : 0<l) (shift : Fin d → Fin l) (S : Finset (Site d))
    {i j : Site d} (hij : i≠j) {x y : Site d} (hx : x∈finiteCore l w shift S i)
    (hy : y∈finiteCore l w shift S j) : (w:ℝ)+1≤dist (embed x) (embed y) := by
  classical
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hij
  have hxk := congrArg (fun f : Site d => f a) hx'.2
  have hyk := congrArg (fun f : Site d => f a) hy'.2
  have hrx := hx'.1 a
  have hry := hy'.1 a
  have h₁ := cubeIndex_residue l shift x a
  have h₂ := cubeIndex_residue l shift y a
  rw [hxk] at h₁; rw [hyk] at h₂
  have h₃ := cubeResidue_nonneg l hl shift x a
  have h₄ := cubeResidue_nonneg l hl shift y a
  have hi : (w:ℤ)+1≤|x a-y a| := by
    rcases lt_or_gt_of_ne ha with h|h
    · have hh : i a+1 ≤ j a := by omega
      have hmul := mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg l)
      have hxy : x a-y a≤ -(w:ℤ)-1 := by nlinarith
      rw [abs_of_nonpos (by omega)]
      omega
    · have hh : j a+1 ≤ i a := by omega
      have hmul := mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg l)
      have hxy : (w:ℤ)+1≤x a-y a := by nlinarith
      rw [abs_of_nonneg (by omega)]
      exact hxy
  have hcoord := PiLp.norm_apply_le (embed x-embed y) a
  change |(x a:ℝ)-(y a:ℝ)|≤‖embed x-embed y‖ at hcoord
  rw [← dist_eq_norm] at hcoord
  exact (by exact_mod_cast hi : (w:ℝ)+1≤|(x a:ℝ)-(y a:ℝ)|).trans hcoord

end
end FiniteRange.Games
