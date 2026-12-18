import FiniteRange.Games.EndpointLocality
import FiniteRange.Games.FieldErgodic

/-! O2: a single nonzero repeated endpoint displacement separates the
translated finite block supports in sufficiently spaced residue classes. -/

open Filter

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

theorem repeated_block_separation (z : Site d) (hz : z≠0) (S : Finset (Site d)) (r : ℝ) :
    ∃ K : ℕ, 0<K ∧ ∀ x : Site d, ∀ i j : ℕ, i≠j → i%K=j%K →
      ∀ u∈((fun y => y+(x+i • z)) '' (S:Set (Site d))),
      ∀ v∈((fun y => y+(x+j • z)) '' (S:Set (Site d))),
      r≤dist (embed u) (embed v) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (finite_sites_shift_separated z hz S S r)
  let K := max N 1
  have hK : 0<K := by dsimp [K]; omega
  refine ⟨K,hK,?_⟩
  have hordered (x : Site d) (i j : ℕ) (hij : i<j) (hmod : i%K=j%K)
      (u : Site d) (hu : u∈((fun y => y+(x+i • z)) '' (S:Set (Site d))))
      (v : Site d) (hv : v∈((fun y => y+(x+j • z)) '' (S:Set (Site d)))) :
      r≤dist (embed u) (embed v) := by
    obtain ⟨u,hu,rfl⟩ := hu
    obtain ⟨v,hv,rfl⟩ := hv
    have hgap : K≤j-i := by
      have h₁ := Nat.mod_add_div i K
      have h₂ := Nat.mod_add_div j K
      rw [hmod] at h₁
      have hq : i/K<j/K := by
        by_contra! h
        have h := Nat.mul_le_mul_left K h
        omega
      have hq' : i/K+1≤j/K := by omega
      have hh := Nat.mul_le_mul_left K hq'
      rw [Nat.mul_add,Nat.mul_one] at hh
      omega
    have h := hN (j-i) ((le_max_left _ _).trans hgap) u hu v hv
    have hshift : v+(x+j • z)=v+(j-i) • z+(x+i • z) := by
      calc
        _ = v+(x+((j-i)+i) • z) := by rw [Nat.sub_add_cancel hij.le]
        _ = _ := by rw [add_nsmul]; abel
    change r≤dist (embed (u+(x+i • z))) (embed (v+(x+j • z)))
    rw [hshift,dist_eq_norm]
    rw [show embed (u+(x+i • z))=embed u+embed (x+i • z) from embed_add _ _,
      show embed (v+(j-i) • z+(x+i • z))=embed (v+(j-i) • z)+embed (x+i • z) from embed_add _ _,
      add_sub_add_right_eq_sub]
    simpa only [dist_eq_norm] using h
  intro x i j hij hmod u hu v hv
  rcases lt_or_gt_of_ne hij with h|h
  · exact hordered x i j h hmod u hu v hv
  · rw [dist_comm]
    exact hordered x j i h hmod.symm v hv u hu

end
end FiniteRange.Games
