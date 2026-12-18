import FiniteRange.Games.Dimension

/-! C6: the cooperative travel distance in the actual extended arrays is
the lattice ℓ¹ distance. A sequence of signed coordinate moves realizes
that distance exactly. -/

namespace FiniteRange.Games

noncomputable section

namespace Counterexample

def latticeDistance₁ {d : ℕ} (x y : Site d) : ℕ :=
  ∑ i, (y i-x i).natAbs

theorem latticeDistance₁_eq_zero {d : ℕ} (x y : Site d) :
    latticeDistance₁ x y=0 ↔ x=y := by
  unfold latticeDistance₁
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ _)
    omega
  · rintro rfl i hi
    simp

theorem latticeDistance₁_decrease_pos {d : ℕ} (x y : Site d) (i : Fin d) (hi : x i<y i) :
    latticeDistance₁ (x+coordinateStep i) y+1 = latticeDistance₁ x y := by
  classical
  have hI : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  unfold latticeDistance₁
  rw [← Finset.sum_erase_add _ _ hI,← Finset.sum_erase_add _ _ hI]
  have he : (∑ j ∈ (Finset.univ.erase i), (y j-(x+coordinateStep i) j).natAbs) =
      ∑ j ∈ (Finset.univ.erase i), (y j-x j).natAbs := by
    apply Finset.sum_congr rfl
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    simp [coordinateStep,hn]
  rw [he]
  simp only [Pi.add_apply,coordinateStep,eq_self_iff_true,if_true]
  have ha : (y i-(x i+1)).natAbs+1 = (y i-x i).natAbs := by omega
  omega

theorem latticeDistance₁_decrease_neg {d : ℕ} (x y : Site d) (i : Fin d) (hi : y i<x i) :
    latticeDistance₁ (x-coordinateStep i) y+1 = latticeDistance₁ x y := by
  classical
  have hI : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ _
  unfold latticeDistance₁
  rw [← Finset.sum_erase_add _ _ hI,← Finset.sum_erase_add _ _ hI]
  have he : (∑ j ∈ (Finset.univ.erase i), (y j-(x-coordinateStep i) j).natAbs) =
      ∑ j ∈ (Finset.univ.erase i), (y j-x j).natAbs := by
    apply Finset.sum_congr rfl
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    simp [coordinateStep,hn]
  rw [he]
  simp only [Pi.sub_apply,coordinateStep,eq_self_iff_true,if_true]
  have ha : (y i-(x i-1)).natAbs+1 = (y i-x i).natAbs := by omega
  omega

/-- Cooperative traversal for every game containing all signed coordinate
moves, as an actual list of row-column pairs. -/
theorem cooperative_travel {d : ℕ} {I J : Type*} (G : Game (Site d) I J)
    (hsteps : ∀ (i : Fin d) x, (∃ row col, G.next x row col=x+coordinateStep i) ∧
      (∃ row col, G.next x row col=x-coordinateStep i)) (x y : Site d) :
    ∃ w : List (I×J), w.length=latticeDistance₁ x y ∧
      w.foldl (fun z a => G.next z a.1 a.2) x = y := by
  generalize hn : latticeDistance₁ x y = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn₀ : n=0
    · have hxy := (latticeDistance₁_eq_zero x y).mp (hn.trans hn₀)
      exact ⟨[],by simp [hn₀],hxy⟩
    · have hxy : x≠y := fun he => hn₀ (hn.symm.trans ((latticeDistance₁_eq_zero x y).mpr he))
      obtain ⟨i,hi⟩ : ∃ i, x i≠y i := by
        by_contra! h
        exact hxy (funext h)
      rcases lt_or_gt_of_ne hi with hi|hi
      · obtain ⟨r,c,hnext⟩ := (hsteps i x).1
        have hdist := latticeDistance₁_decrease_pos x y i hi
        have hlt : latticeDistance₁ (x+coordinateStep i) y<n := by omega
        obtain ⟨w,hw,he⟩ := ih _ hlt (x+coordinateStep i) rfl
        exact ⟨(r,c)::w,by simp [hw]; omega,by simpa [List.foldl_cons,hnext] using he⟩
      · obtain ⟨r,c,hnext⟩ := (hsteps i x).2
        have hdist := latticeDistance₁_decrease_neg x y i hi
        have hlt : latticeDistance₁ (x-coordinateStep i) y<n := by omega
        obtain ⟨w,hw,he⟩ := ih _ hlt (x-coordinateStep i) rfl
        exact ⟨(r,c)::w,by simp [hw]; omega,by simpa [List.foldl_cons,hnext] using he⟩

theorem extended_cooperative_travel (n : ℕ) (ω : BondField (Site (n+2))) (x y : Site (n+2)) :
    ∃ w : List (Option Row × (Column ⊕ ExtraAction n)), w.length=latticeDistance₁ x y ∧
      w.foldl (fun z a => (extendedGame n ω).next z a.1 a.2) x = y :=
  cooperative_travel (extendedGame n ω) (extendedGame_all_signed_steps n ω) x y

theorem planar_cooperative_travel (ω : BondField (Site 2)) (x y : Site 2) :
    ∃ w : List (Row×Column), w.length=latticeDistance₁ x y ∧
      w.foldl (fun z a => (planarGame ω).next z a.1 a.2) x = y :=
  cooperative_travel (planarGame ω) (planarGame_all_signed_steps ω) x y

end Counterexample
end
end FiniteRange.Games
