import FiniteRange.Games.RealMoveBasis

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

theorem addEquiv_integer_embed (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (n : ℤ) :
    embed (e n).val=(n:ℝ) • embed (e 1).val := by
  have he : e n=n • e 1 := by
    rw [← map_zsmul e]
    simp
  rw [he]
  change (siteEmbedHom d) (n • (e 1).val)=(n:ℝ) • embed (e 1).val
  rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ]
  rfl

theorem rankOneCoordinates_distance (q : I→J→Site d) (h : Module.finrank ℝ (moveSpan q)=1) (x y : ℤ) :
    dist (embed (rankOneCoordinates q h x).val) (embed (rankOneCoordinates q h y).val)=
      ‖embed (rankOneCoordinates q h 1).val‖*|((y-x:ℤ):ℝ)| := by
  rw [dist_eq_norm,addEquiv_integer_embed q (rankOneCoordinates q h) x,
    addEquiv_integer_embed q (rankOneCoordinates q h) y,← sub_smul,norm_smul,Real.norm_eq_abs,Int.cast_sub,abs_sub_comm,mul_comm]

theorem rankOneCoordinates_spacing (q : I→J→Site d) (h : Module.finrank ℝ (moveSpan q)=1) :
    1≤‖embed (rankOneCoordinates q h 1).val‖ := by
  let e := rankOneCoordinates q h
  by_contra! hn
  have hz : (e 1).val=0 := by
    funext i
    have hh := (PiLp.norm_apply_le (embed (e 1).val) i).trans_lt hn
    change |((e 1).val i:ℝ)|<1 at hh
    have hz : |(e 1).val i|<(1:ℤ) := by exact_mod_cast hh
    rw [abs_lt] at hz
    change (e 1).val i=0
    omega
  have he : e 1=0 := Subtype.ext hz
  rw [← e.map_zero] at he
  exact (one_ne_zero : (1:ℤ)≠0) (e.injective he)

theorem rankOneCoordinate_geometry (q : I→J→Site d) (h : Module.finrank ℝ (moveSpan q)=1) :
    ∃ e : ℤ ≃+ moveGroup q, 1≤‖embed (e 1).val‖ ∧ ∀ x y : ℤ,
      dist (embed (e x).val) (embed (e y).val)=‖embed (e 1).val‖*|((y-x:ℤ):ℝ)| :=
  ⟨rankOneCoordinates q h,rankOneCoordinates_spacing q h,rankOneCoordinates_distance q h⟩

end
end FiniteRange.Games
