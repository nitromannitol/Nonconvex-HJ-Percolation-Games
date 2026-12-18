import FiniteRange.Games.RealMoveBasis
import Mathlib.Algebra.Order.Floor.Ring

/-! H2/H3/H4: the actual embedded move lattice has a finite covering
radius in its real span. Rounding each real basis coordinate to an
integer bounds the error by the sum of the basis vector lengths. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

theorem moveGroup_coversSpace (q : I → J → Site d) :
    ∃ C : ℝ, ∀ v : moveSpan q, ∃ x : moveGroup q,
      ‖moveGroupPosition q x-v‖≤C := by
  classical
  let b := realMoveBasis q
  let C := ∑ i : MoveBasisIndex q, ‖b i‖
  refine ⟨C,?_⟩
  intro v
  let m := fun i : MoveBasisIndex q => ⌊b.repr v i⌋
  let z (i : MoveBasisIndex q) : moveGroup q := ⟨latticeBasisVector q i,(latticeBasis q i).property⟩
  let x : moveGroup q := ∑ i : MoveBasisIndex q, m i • z i
  have hb (i : MoveBasisIndex q) : moveGroupPosition q (z i)=b i := by
    apply Subtype.ext
    change embed (latticeBasisVector q i)=((realMoveBasis q i:moveSpan q):Space d)
    rw [realMoveBasis_apply]
  have hx : moveGroupPosition q x=∑ i : MoveBasisIndex q, ((m i:ℤ):ℝ) • b i := by
    unfold x
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,hb,Int.cast_smul_eq_zsmul]
  have he : moveGroupPosition q x-v=
      ∑ i : MoveBasisIndex q, (((m i:ℤ):ℝ)-b.repr v i) • b i := by
    rw [hx]
    simp_rw [sub_smul,Finset.sum_sub_distrib,b.sum_repr]
  refine ⟨x,?_⟩
  rw [he]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have h₁ := Int.floor_le (b.repr v i)
  have h₂ := Int.lt_floor_add_one (b.repr v i)
  change (m i:ℝ)≤b.repr v i at h₁
  change b.repr v i<(m i:ℝ)+1 at h₂
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith,by linarith⟩ : |(m i:ℝ)-b.repr v i|≤1)
    (norm_nonneg _)).trans_eq (one_mul _)

end
end FiniteRange.Games
