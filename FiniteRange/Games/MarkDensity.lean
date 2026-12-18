import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! O2: small density of bad translates forces an unmarked integer on
both sides of every tested index, by counting the enclosing interval. -/

namespace FiniteRange.Games

noncomputable section

/-- The set of marked indices in the centered interval [-N,N]. -/
def markedIndices (mark : ℤ → Prop) (N : ℕ) : Finset ℤ := by
  classical
  exact (Finset.Icc (-(N:ℤ)) N).filter mark

theorem nearby_unmarked (mark : ℤ → Prop) (N R a : ℕ) (j : ℤ)
    (ha : 0<a) (hR : R+a≤N) (hj : |j|≤R)
    (hcount : (markedIndices mark N).card≤a) :
    ∃ l r : ℤ, j-a≤l ∧ l≤j ∧ j≤r ∧ r≤j+a ∧ ¬mark l ∧ ¬mark r := by
  classical
  have hJ := abs_le.mp hj
  have hex (u v : ℤ) (hu : -(N:ℤ)≤u) (hv : v≤N) (hw : a≤v-u) :
      ∃ k : ℤ, u≤k∧k≤v∧¬mark k := by
    by_contra! hno
    have hsub : Finset.Icc u v⊆markedIndices mark N := by
      intro k hk
      obtain ⟨hku,hkv⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu.trans hku,hkv.trans hv⟩,hno k hku hkv⟩
    have hcard := (Finset.card_le_card hsub).trans hcount
    rw [Int.card_Icc] at hcard
    omega
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := hex (j-a) j (by omega) (by omega) (by omega)
  obtain ⟨r,hr₁,hr₂,hr₃⟩ := hex j (j+a) (by omega) (by omega) (by omega)
  exact ⟨l,r,hl₁,hl₂,hr₁,hr₂,hl₃,hr₃⟩

end
end FiniteRange.Games
