import FiniteRange.Games.MoveLattice
import FiniteRange.Games.Criteria
import Mathlib.LinearAlgebra.Dimension.Basic

/-! G1(ii), G3 and G4: independent displacement axes give nonzero
separate-sign jumps and rank at least two for the actual move span. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

def separatedAxes (u v : Site d) (k : Fin 2) : Space d := if k=0 then embed u else embed v

theorem separated_moves_ne_zero (u v : Site d)
    (hlin : LinearIndependent ℝ (separatedAxes u v)) (i j : Bool) : separatedMoves u v i j≠0 := by
  intro hzero
  have h := congrArg embed hzero
  rw [embed_zero] at h
  let c : Fin 2 → ℝ := fun k => if k=0 then (if i then 1 else -1) else (if j then 1 else -1)
  have he : ∑ k, c k • separatedAxes u v k=0 := by
    rw [Fin.sum_univ_two]
    cases i <;> cases j <;> simpa [c,separatedAxes,separatedMoves,signed,embed_add,embed_neg] using h
  have hz := (Fintype.linearIndependent_iff.mp hlin) c he 0
  cases i <;> norm_num [c] at hz

theorem separated_axes_mem_span (u v : Site d) (k : Fin 2) :
    separatedAxes u v k∈moveSpan (separatedMoves u v) := by
  let Q := moveSpan (separatedMoves u v)
  have hm (i j : Bool) : embed (separatedMoves u v i j)∈Q :=
    Submodule.subset_span ⟨(i,j),rfl⟩
  have hu : embed u∈Q := by
    have h := Q.smul_mem (1/2:ℝ) (Q.add_mem (hm true true) (hm true false))
    have he : embed (separatedMoves u v true true)+embed (separatedMoves u v true false)=(2:ℝ) • embed u := by
      simp [separatedMoves,signed,embed_add,embed_neg,two_smul]
      abel
    rw [he,smul_smul] at h
    norm_num at h
    exact h
  have hv : embed v∈Q := by
    have h := Q.smul_mem (1/2:ℝ) (Q.add_mem (hm true true) (hm false true))
    have he : embed (separatedMoves u v true true)+embed (separatedMoves u v false true)=(2:ℝ) • embed v := by
      simp [separatedMoves,signed,embed_add,embed_neg,two_smul]
      abel
    rw [he,smul_smul] at h
    norm_num at h
    exact h
  fin_cases k
  · simpa [separatedAxes] using hu
  · simpa [separatedAxes] using hv

theorem separated_move_rank (u v : Site d) (hlin : LinearIndependent ℝ (separatedAxes u v)) :
    1 < Module.rank ℝ (moveSpan (separatedMoves u v)) := by
  let Q := moveSpan (separatedMoves u v)
  let w : Fin 2 → Q := fun k => ⟨separatedAxes u v k,separated_axes_mem_span u v k⟩
  have hw : LinearIndependent ℝ w := LinearIndependent.of_comp Q.subtype (by exact hlin)
  have h := hw.cardinal_le_rank
  rw [Cardinal.mk_fin] at h
  exact (by norm_num : (1:Cardinal)<2).trans_le h

/-- Natural finite-dimensional rank form used by the concrete criterion. -/
theorem separated_move_finrank (u v : Site d) (hlin : LinearIndependent ℝ (separatedAxes u v)) :
    1 < Module.finrank ℝ (moveSpan (separatedMoves u v)) := by
  have hr := separated_move_rank u v hlin
  rw [← Module.finrank_eq_rank] at hr
  exact_mod_cast hr

end
end FiniteRange.Games
