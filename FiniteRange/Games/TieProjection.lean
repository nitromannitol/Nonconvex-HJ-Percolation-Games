import FiniteRange.Games.EscapeCover
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! O4: projection onto the span of the bounded differences of pure
subtree forms is bounded itself. Subtracting this projection kills
those differences exactly, with bounded changes to every other form. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype K] [Nonempty K]

theorem finite_inner_projection_bound (v : K→E) (B : ℝ) :
    let V := Submodule.span ℝ (Set.range v)
    ∃ R>0, ∀ p : E, (∀ k, |⟪p,v k⟫|≤B) → ‖V.orthogonalProjectionOnto p‖≤R := by
  classical
  let V := Submodule.span ℝ (Set.range v)
  let loss (k : K) (p : V) := |⟪(p:E),v k⟫|
  have hcont (k : K) : Continuous (loss k) := (continuous_subtype_val.inner continuous_const).abs
  have hhom (k : K) (p : V) (t : ℝ) (ht : 0≤t) : loss k (t • p)=t*loss k p := by
    change |⟪t • (p:E),v k⟫|=t*|⟪(p:E),v k⟫|
    rw [real_inner_smul_left,abs_mul,abs_of_nonneg ht]
  have hzero (p : V) (hp : ‖p‖=1) (_ : (fun _ : V => (0:ℝ)) p=0) : ∃ k, 0<loss k p := by
    by_contra! h
    let F : Submodule ℝ E := LinearMap.ker ((innerSL ℝ (p:E)).toLinearMap)
    have hsub : V≤F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      change ⟪(p:E),v k⟫=0
      exact abs_eq_zero.mp (le_antisymm (h k) (abs_nonneg _))
    have hh := hsub p.property
    change ⟪(p:E),(p:E)⟫=0 at hh
    rw [real_inner_self_eq_norm_sq] at hh
    change ‖(p:E)‖=1 at hp
    rw [hp] at hh
    norm_num at hh
  obtain ⟨R,hR,hcover⟩ := compact_escape_cover (fun _ : V => (0:ℝ)) loss continuous_const hcont
    (fun _ _ _ => by ring) hhom hzero 0 (B+1)
  refine ⟨R,hR,?_⟩
  intro p hp
  let r := V.orthogonalProjectionOnto p
  by_contra! hr
  obtain ⟨k,hk⟩ := hcover r hr.le (by simp)
  let w : V := ⟨v k,Submodule.subset_span ⟨k,rfl⟩⟩
  have he : ⟪(r:E),v k⟫=⟪p,v k⟫ := V.inner_orthogonalProjectionOnto_eq_of_mem_right w p
  change B+1≤|⟪(r:E),v k⟫| at hk
  rw [he] at hk
  linarith only [hk,hp k]

theorem finite_inner_projection_residual (v : K→E) (p : E) :
    let V := Submodule.span ℝ (Set.range v)
    ∀ k, ⟪p-(V.orthogonalProjectionOnto p:E),v k⟫=0 := by
  intro V k
  let w : V := ⟨v k,Submodule.subset_span ⟨k,rfl⟩⟩
  rw [inner_sub_left,show ⟪(V.orthogonalProjectionOnto p:E),v k⟫=⟪p,v k⟫ from
    V.inner_orthogonalProjectionOnto_eq_of_mem_right w p,sub_self]

theorem finite_inner_projection_difference (v : K→E) (p z : E) (B : ℝ)
    (hb : ‖(Submodule.span ℝ (Set.range v)).orthogonalProjectionOnto p‖≤B) :
    |⟪p,z⟫-⟪p-((Submodule.span ℝ (Set.range v)).orthogonalProjectionOnto p:E),z⟫|≤B*‖z‖ := by
  rw [inner_sub_left,sub_sub_cancel]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

end
end FiniteRange.Games
