import FiniteRange.Games.MoveCoefficients
import FiniteRange.Games.GroupedSpatial

/-! S4: if every move has its negative in the array, all elements of
the actual generated group are nonnegative sums of moves. In particular,
this supplies the finite positive basis representations for the
separate-sign case. -/

namespace FiniteRange.Games

noncomputable section

variable {X K : Type*} [AddCommGroup X] [Fintype K]

theorem directionSum_single (e : K → X) (i : K) :
    ∃ m : K→ℕ, e i=directionSum e m := by
  classical
  refine ⟨fun j => if j=i then 1 else 0,?_⟩
  unfold directionSum
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem directionSum_add (e : K → X) (m n : K→ℕ) :
    directionSum e m+directionSum e n=directionSum e (fun i => m i+n i) := by
  unfold directionSum
  simp only [add_nsmul,Finset.sum_add_distrib]

theorem nonnegative_range_sum_of_symmetric (e : K → X)
    (hneg : ∀ i, ∃ j, e j= -e i) (z : X) (hz : z∈AddSubgroup.closure (Set.range e)) :
    ∃ m : K→ℕ, z=directionSum e m := by
  classical
  let P := fun z : X => ∃ m : K→ℕ, z=directionSum e m
  have ha (x y : X) (hx : P x) (hy : P y) : P (x+y) := by
    obtain ⟨m,hm⟩ := hx
    obtain ⟨n,hn⟩ := hy
    exact ⟨fun i => m i+n i,by rw [hm,hn,directionSum_add]⟩
  have h : P z∧P (-z) := by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      obtain ⟨j,hj⟩ := hneg i
      exact ⟨directionSum_single e i,by rw [← hj]; exact directionSum_single e j⟩
    | zero =>
      have hzero : P 0 := ⟨fun _ => 0,by simp [directionSum]⟩
      exact ⟨hzero,by rw [neg_zero]; exact hzero⟩
    | add x y _ _ hx hy =>
      exact ⟨ha x y hx.1 hy.1,by rw [neg_add]; exact ha (-x) (-y) hx.2 hy.2⟩
    | neg x _ hx => exact ⟨hx.2,by rw [neg_neg]; exact hx.1⟩
  exact h.1

variable {d : ℕ}

theorem separated_basis_nonnegative (u v : Site d) (k : MoveBasisIndex (separatedMoves u v)) :
    ∃ m : Bool×Bool→ℕ,
      latticeBasisVector (separatedMoves u v) k=∑ a : Bool×Bool, m a • separatedMoves u v a.1 a.2 := by
  let e := fun a : Bool×Bool => separatedMoves u v a.1 a.2
  have hneg (i : Bool×Bool) : ∃ j, e j= -e i := by
    obtain ⟨i,j⟩ := i
    refine ⟨(!i,!j),?_⟩
    cases i <;> cases j <;> simp [e,separatedMoves,signed] <;> abel
  exact nonnegative_range_sum_of_symmetric e hneg _ (latticeBasis (separatedMoves u v) k).property

end
end FiniteRange.Games
