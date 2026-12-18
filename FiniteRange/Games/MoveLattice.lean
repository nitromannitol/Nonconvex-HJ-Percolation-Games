import FiniteRange.Games.RandomField
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Free

/-! G1: the generated integer group and its real span. Relative positions
in a move-lattice translate lie in the real slope space, and the integer
group admits a finite lattice basis. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

theorem embed_zero : embed (0 : Site d) = 0 := by
  ext i
  simp [embed]

theorem embed_neg (x : Site d) : embed (-x) = -embed x := by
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

def RelativeSite (q : I → J → Site d) (origin : Site d) :=
  {x : Site d // x ∈ MoveTranslate q origin}

def relativeEmbed (q : I → J → Site d) (origin : Site d) (x : RelativeSite q origin) :
    ↥(moveSpan q) :=
  ⟨embed (x.val-origin),moveGroup_embed q x.property⟩

def latticeBasis (q : I → J → Site d) :
    Module.Basis (Fin (Module.finrank ℤ (moveGroup q).toIntSubmodule)) ℤ (moveGroup q).toIntSubmodule :=
  Module.finBasis ℤ _

/-- Adding a move preserves the actual integer translate. -/
def relativeNext (q : I → J → Site d) (origin : Site d) (x : RelativeSite q origin) (i : I) (j : J) :
    RelativeSite q origin :=
  ⟨x.val+q i j,moveTranslate_closed q origin x.val x.property i j⟩

theorem relativeEmbed_next (q : I → J → Site d) (origin : Site d) (x : RelativeSite q origin)
    (i : I) (j : J) :
    (relativeEmbed q origin (relativeNext q origin x i j) : Space d) =
      (relativeEmbed q origin x : Space d)+embed (q i j) := by
  change embed (x.val+q i j-origin) = embed (x.val-origin)+embed (q i j)
  rw [← embed_add]
  congr 1
  abel

end
end FiniteRange.Games
