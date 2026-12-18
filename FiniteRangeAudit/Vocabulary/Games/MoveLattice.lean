import FiniteRangeAudit.Vocabulary.Games.RandomField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID

/- Copied verbatim from `FiniteRange/Games/MoveLattice.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G1: the generated integer group and its real span. Relative positions
in a move-lattice translate lie in the real slope space, and the integer
group admits a finite lattice basis. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

theorem embed_zero : embed (0 : Site d) = 0 := by
  ext i
  simp [embed]

/-- The embedding is an additive homomorphism. -/
def siteEmbedHom (d : ℕ) : Site d →+ Space d where
  toFun := embed
  map_zero' := embed_zero
  map_add' := embed_add

theorem moveGroup_embed (q : I → J → Site d) {x : Site d} (hx : x ∈ moveGroup q) :
    embed x ∈ moveSpan q := by
  let G := (moveSpan q).toAddSubgroup.comap (siteEmbedHom d)
  have hg : moveGroup q ≤ G := by
    apply (AddSubgroup.closure_le (K := G)).mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.subset_span ⟨(i,j),rfl⟩
  exact hg hx

def latticeBasis (q : I → J → Site d) :
    Module.Basis (Fin (Module.finrank ℤ (moveGroup q).toIntSubmodule)) ℤ (moveGroup q).toIntSubmodule :=
  Module.finBasis ℤ _

end
end FiniteRange.Games
