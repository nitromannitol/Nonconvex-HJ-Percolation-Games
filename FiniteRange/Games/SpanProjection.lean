import FiniteRange.Games.MoveLattice

/-! S5: a nonzero slope in the actual real move span has a nonzero
projection onto some allowed move, including when the ambient lattice
rank is smaller than the dimension. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

theorem moveSpan_nonzero_projection (q : I → J → Site d) (p : Space d)
    (hp : p∈moveSpan q) (hne : p≠0) : ∃ i j, linearPotential p (q i j)≠0 := by
  by_contra! h
  let F : Submodule ℝ (Space d) := LinearMap.ker ((innerSL ℝ p).toLinearMap)
  have hsub : moveSpan q≤F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact h i j
  have hh := hsub hp
  change ⟪p,p⟫=0 at hh
  rw [real_inner_self_eq_norm_sq] at hh
  have hn : ‖p‖=0 := by nlinarith [norm_nonneg p]
  exact hne (norm_eq_zero.mp hn)

end
end FiniteRange.Games
