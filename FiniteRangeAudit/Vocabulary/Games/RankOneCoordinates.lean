import FiniteRangeAudit.Vocabulary.Games.RealMoveBasis

/- Copied verbatim from `FiniteRange/Games/RankOneCoordinates.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1 rank one: the actual integer move group is additively equivalent
 to ℤ, with the exact constant Euclidean spacing of its primitive basis. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

theorem moveGroup_finrank_eq (q : I→J→Site d) :
    Module.finrank ℤ (moveGroup q).toIntSubmodule=Module.finrank ℝ (moveSpan q) := by
  rw [Module.finrank_eq_card_basis (realMoveBasis q)]
  exact (Fintype.card_fin _).symm

def rankOneCoordinates (q : I→J→Site d) (h : Module.finrank ℝ (moveSpan q)=1) : ℤ ≃+ moveGroup q := by
  let hfin : Module.finrank ℤ (moveGroup q).toIntSubmodule=1 := (moveGroup_finrank_eq q).trans h
  let i₀ : MoveBasisIndex q := ⟨0,by rw [hfin]; decide⟩
  let b : moveGroup q := latticeBasis q i₀
  have hi (i : MoveBasisIndex q) : i=i₀ := (finCongr hfin).injective (Subsingleton.elim _ _)
  refine
    { toFun := fun k => k • b
      invFun := fun x => (latticeBasis q).repr x i₀
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro k
    change (latticeBasis q).repr (k • latticeBasis q i₀) i₀=k
    rw [map_smul,Module.Basis.repr_self]
    simp
  · intro x
    apply Subtype.ext
    have hs := latticeBasisVector_sum q x
    rw [Finset.sum_eq_single i₀ (fun i hi' hne => (hne (hi i)).elim)
      (fun hn => (hn (Finset.mem_univ _)).elim)] at hs
    exact hs
  · intro x y
    exact add_zsmul b x y

end
end FiniteRange.Games
