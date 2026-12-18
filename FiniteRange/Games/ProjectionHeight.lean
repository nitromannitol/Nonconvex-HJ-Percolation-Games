import FiniteRange.Games.MoveLattice
import FiniteRange.Games.Tilt

/-! S3: the integer projection onto the ordinary nonzero lattice jump.
It gives strictly positive integer progress and a Euclidean distance
bound, as required by the residue-class separation argument. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

def integerDot (u : Site d) : Site d →+ ℤ where
  toFun x := ∑ i, u i*x i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem integerDot_real (u x : Site d) :
    ((integerDot u x:ℤ):ℝ)=linearPotential (embed u) x := by
  change ((∑ i, u i*x i:ℤ):ℝ)=⟪embed u,embed x⟫
  rw [PiLp.inner_apply]
  simp [embed,Int.cast_sum,Int.cast_mul,mul_comm]

theorem integerDot_positive (u : Site d) (hu : u≠0) : 1 ≤ integerDot u u := by
  have he : 0<(integerDot u u:ℝ) := by
    rw [integerDot_real]
    change 0<⟪embed u,embed u⟫
    rw [real_inner_self_eq_norm_sq]
    have hn : embed u≠0 := fun h => hu (embed_injective (h.trans embed_zero.symm))
    positivity
  have hz : (0:ℤ) < integerDot u u := by exact_mod_cast he
  omega

theorem integerDot_dist (u x y : Site d) :
    |((integerDot u x-integerDot u y:ℤ):ℝ)| ≤ ‖embed u‖*dist (embed x) (embed y) := by
  rw [← map_sub,integerDot_real]
  have h := linearPotential_bound (embed u) (x-y)
  have hsub : embed (x-y)=embed x-embed y := by
    have h := embed_add (x-y) y
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  rw [hsub,← dist_eq_norm] at h
  exact h

end
end FiniteRange.Games
