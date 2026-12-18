import FiniteRange.Games.RealMoveBasis
import FiniteRange.Games.OnePlayerUniform
import FiniteRange.Games.DirectionChain

/-! G1/S4/O2: express the integer basis in fixed finite signed sums of
the actual moves. The integer-coordinate bound then gives a linear
coefficient bound for every lattice displacement. -/

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem move_group_coefficient_bound (q : I → J → Site d) :
    ∃ H : ℝ, 0≤H∧∀ x : moveGroup q, ∃ m : I×J→ℤ,
      x.val=∑ a : I×J, m a • q a.1 a.2 ∧
      ∀ a, |(m a:ℝ)|≤H*‖embed x.val‖ := by
  classical
  obtain ⟨C,hC,hbound⟩ := realMoveBasis_coordinate_bound q
  have hgen (k : MoveBasisIndex q) : ∃ w : I×J→ℤ,
      latticeBasisVector q k=∑ i : I×J, w i • q i.1 i.2 :=
    closure_range_integer_sum (fun a : I×J => q a.1 a.2) (latticeBasisVector q k) (latticeBasis q k).property
  choose w hw using hgen
  let W : ℝ := ∑ k : MoveBasisIndex q, ∑ a : I×J, |(w k a:ℝ)|
  have hW : 0≤W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C*W,mul_nonneg hC hW,?_⟩
  intro x
  let m := fun a : I×J => ∑ k : MoveBasisIndex q, (latticeBasis q).repr x k*w k a
  refine ⟨m,?_,?_⟩
  · unfold m
    simp_rw [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,← hw]
    exact (latticeBasisVector_sum q x).symm
  · intro a
    unfold m
    push_cast
    calc
      _ ≤ ∑ k : MoveBasisIndex q, |(((latticeBasis q).repr x k:ℤ):ℝ)*(w k a:ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : MoveBasisIndex q, (C*‖embed x.val‖)*(∑ i : I×J, |(w k i:ℝ)|) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact mul_le_mul (hbound x k) (Finset.single_le_sum (f := fun i => |(w k i:ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ a)) (abs_nonneg _) (by positivity)
      _ = _ := by rw [← Finset.mul_sum]; dsimp [W]; ring

theorem move_group_signed_representation (q : I → J → Site d)
    (hgen : ∀ k : MoveBasisIndex q, ∃ m : (I×J)→ℕ,
      latticeBasisVector q k=∑ a : I×J, m a • q a.1 a.2) :
    ∃ H≥(0:ℝ), ∀ x : moveGroup q,
      (∀ k, 0≤(realMoveBasis q).coord k (moveGroupPosition q x)) →
      ∃ m : (I×J)→ℕ, x.val=directionSum (fun a : I×J => q a.1 a.2) m ∧
        (∑ a : I×J, (m a:ℝ))≤H*‖embed x.val‖ := by
  classical
  choose w hw using hgen
  obtain ⟨C,hC,hcoord⟩ := realMoveBasis_coordinate_bound q
  let W : ℝ := ∑ k : MoveBasisIndex q, ∑ a : I×J, (w k a:ℝ)
  have hW : 0≤W := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
  refine ⟨C*W,mul_nonneg hC hW,?_⟩
  intro x hx
  let n := fun k : MoveBasisIndex q => ((latticeBasis q).repr x k).toNat
  have hn (k : MoveBasisIndex q) : (n k:ℤ)=(latticeBasis q).repr x k := by
    have h := hx k
    rw [realMoveBasis_coordinate] at h
    exact Int.toNat_of_nonneg (by exact_mod_cast h)
  have hsum : x.val=∑ k : MoveBasisIndex q, n k • latticeBasisVector q k := by
    have h := latticeBasisVector_sum q x
    simp_rw [← hn] at h
    simpa only [natCast_zsmul] using h.symm
  let m := fun a : I×J => ∑ k : MoveBasisIndex q, n k*w k a
  refine ⟨m,?_,?_⟩
  · rw [direction_sum_basis (fun a : I×J => q a.1 a.2) (latticeBasisVector q) w (fun k => (hw k).symm) n]
    exact hsum
  · unfold m
    push_cast
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ k : MoveBasisIndex q, (C*‖embed x.val‖)*(∑ a : I×J, (w k a:ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
        have h := hcoord x k
        rw [← hn,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at h
        exact h
      _ = _ := by rw [← Finset.mul_sum]; dsimp [W]; ring

end
end FiniteRange.Games
