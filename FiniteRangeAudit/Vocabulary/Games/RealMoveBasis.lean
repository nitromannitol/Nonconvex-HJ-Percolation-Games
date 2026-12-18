import FiniteRangeAudit.Vocabulary.Games.MoveGroupBridge
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/- Copied verbatim from `FiniteRange/Games/RealMoveBasis.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1/S4: the integer move-group basis remains linearly independent
after embedding into Euclidean space and spans exactly the real move
span. Its real coordinates are the actual integer coordinates on
the lattice, with a uniform linear norm bound. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

abbrev MoveBasisIndex (q : I → J → Site d) :=
  Fin (Module.finrank ℤ (moveGroup q).toIntSubmodule)

def latticeBasisVector (q : I → J → Site d) (i : MoveBasisIndex q) : Site d :=
  (latticeBasis q i).val

theorem latticeBasisVector_linearIndependent (q : I → J → Site d) :
    LinearIndependent ℤ (latticeBasisVector q) :=
  (latticeBasis q).linearIndependent.map' (moveGroup q).toIntSubmodule.subtype
    (by rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)

theorem latticeBasisVector_real_independent (q : I → J → Site d) :
    LinearIndependent ℝ (fun i : MoveBasisIndex q => embed (latticeBasisVector q i)) := by
  have h : LinearIndependent ℝ (fun i : MoveBasisIndex q =>
      (algebraMap ℤ ℝ) ∘ latticeBasisVector q i) :=
    linearIndependent_algebraMap_comp_iff.mpr (latticeBasisVector_linearIndependent q)
  have h' := h.map' (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
    (by rw [LinearMap.ker_eq_bot]; exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective)
  exact h'

theorem latticeBasisVector_sum (q : I → J → Site d) (x : moveGroup q) :
    ∑ i : MoveBasisIndex q, (latticeBasis q).repr x i • latticeBasisVector q i=x.val := by
  have h := congrArg (moveGroup q).toIntSubmodule.subtype ((latticeBasis q).sum_repr x)
  simp only [map_sum,map_smul,Submodule.subtype_apply] at h
  exact h

theorem latticeBasisVector_span (q : I → J → Site d) :
    Submodule.span ℝ (Set.range (fun i : MoveBasisIndex q => embed (latticeBasisVector q i)))=moveSpan q := by
  let S := Submodule.span ℝ (Set.range (fun i : MoveBasisIndex q => embed (latticeBasisVector q i)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact moveGroup_embed q (latticeBasis q i).property
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    let x : moveGroup q := ⟨q i j,AddSubgroup.subset_closure ⟨(i,j),rfl⟩⟩
    have h := congrArg embed (latticeBasisVector_sum q x)
    change embed (∑ i : MoveBasisIndex q, (latticeBasis q).repr x i • latticeBasisVector q i)=embed (q i j) at h
    rw [← show (siteEmbedHom d) (∑ i : MoveBasisIndex q, (latticeBasis q).repr x i • latticeBasisVector q i)=
      embed (∑ i : MoveBasisIndex q, (latticeBasis q).repr x i • latticeBasisVector q i) by rfl,
      map_sum] at h
    simp only [map_zsmul,siteEmbedHom,AddMonoidHom.coe_mk,ZeroHom.coe_mk] at h
    change embed (q i j)∈S
    rw [← h]
    exact S.sum_mem fun k _ => S.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨k,rfl⟩) _

def realMoveBasis (q : I → J → Site d) : Module.Basis (MoveBasisIndex q) ℝ (moveSpan q) :=
  (Module.Basis.span (latticeBasisVector_real_independent q)).map
    (LinearEquiv.ofEq _ _ (latticeBasisVector_span q))

end
end FiniteRange.Games
