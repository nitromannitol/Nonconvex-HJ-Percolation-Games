import FiniteRange.Games.DirectionSign
import FiniteRange.Games.SeparatedCone
import FiniteRange.Games.SpanProjection
import FiniteRange.Games.Tilt
import FiniteRange.Games.EscapeCover

/-! S2/S5: a single player able to force exact visits throughout a
move translate has a strictly signed pure symbol at every nonzero
slope in the actual move span. Compactness makes its bounded-symbol
sublevel sets bounded. -/

namespace FiniteRange.Games

noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem visit_symbol_signed (q : I → J → Site d) (g : Site d → I → J → ℝ) (rule : Rule)
    (p : Space d) (hp : p∈moveSpan q) (hp₀ : p≠0)
    (hvisit : (∀ z∈moveGroup q, ∃ C, (latticeGame q g).ForcesMinVisit rule 0 z C) ∨
      (∀ z∈moveGroup q, ∃ C, (latticeGame q g).ForcesMaxVisit rule 0 z C)) :
    symbol q rule p≠0 := by
  obtain ⟨i,j,hij⟩ := moveSpan_nonzero_projection q p hp hp₀
  let w := q i j
  have hw : w∈moveGroup q := AddSubgroup.subset_closure ⟨(i,j),rfl⟩
  let e := if 0<linearPotential p w then w else -w
  have he : e∈moveGroup q := by dsimp [e]; split; exact hw; exact (moveGroup q).neg_mem hw
  have hp' : 0<linearPotential p e := by
    dsimp [e]
    split
    · assumption
    · rw [map_neg]
      change linearPotential p w≠0 at hij
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹¬0<linearPotential p w›) hij)
  let f := fun ij : I×J => |linearPotential p (q ij.1 ij.2)|
  let B := finiteMax f
  have hB : 0≤B := abs_nonneg _
  have hbound (i : I) (j : J) : |(-linearPotential p) (q i j)|≤B := by
    change |-linearPotential p (q i j)|≤B
    rw [abs_neg]
    exact le_finiteMax f (i,j)
  rcases hvisit with hmin|hmax
  · obtain ⟨C,hC⟩ := hmin e he
    have hs := min_visit_symbol_negative q g (-linearPotential p) rule hB hbound 0 e (by simpa using neg_lt_zero.mpr hp') hC
    change symbol q rule p<0 at hs
    exact ne_of_lt hs
  · obtain ⟨C,hC⟩ := hmax (-e) ((moveGroup q).neg_mem he)
    have hs := max_visit_symbol_positive q g (-linearPotential p) rule hB hbound 0 (-e) (by simpa using hp') hC
    change 0<symbol q rule p at hs
    exact ne_of_gt hs

theorem visit_symbol_bounded (q : I → J → Site d) (g : Site d → I → J → ℝ) (rule : Rule)
    (hvisit : (∀ z∈moveGroup q, ∃ C, (latticeGame q g).ForcesMinVisit rule 0 z C) ∨
      (∀ z∈moveGroup q, ∃ C, (latticeGame q g).ForcesMaxVisit rule 0 z C))
    (K : ℝ) : ∃ R : ℝ, 0<R∧∀ p : Space d, p∈moveSpan q → |symbol q rule p|≤K → ‖p‖<R := by
  let E := ↥(moveSpan q)
  let σ : E → ℝ := fun p => symbol q rule p
  have hcont : Continuous σ := by
    have h : Continuous (fun p : E => matrixValue rule (fun i j => -linearPotential (p:Space d) (q i j))) := by
      have h₁ (i : I) (j : J) : Continuous (fun p : E => -linearPotential (p:Space d) (q i j)) :=
        ((linearPotential_continuous_slope (q i j)).comp continuous_subtype_val).neg
      have hmin (f : J → E → ℝ) (hf : ∀ j, Continuous (f j)) : Continuous (fun p => finiteMin (fun j => f j p)) := by
        have he : (fun p : E => finiteMin (fun j => f j p))=(fun p => -finiteMax (fun j => -f j p)) := by
          funext p
          rw [finiteMax_neg,neg_neg]
        rw [he]
        exact (continuous_finiteMax_functions (fun j p => -f j p) (fun j => (hf j).neg)).neg
      have hmaxmin := continuous_finiteMax_functions (fun i (p : E) => finiteMin (fun j => -linearPotential (p:Space d) (q i j)))
        (fun i => hmin _ (h₁ i))
      have hminmax := hmin (fun j (p : E) => finiteMax (fun i => -linearPotential (p:Space d) (q i j)))
        (fun j => continuous_finiteMax_functions (fun i (p : E) => -linearPotential (p:Space d) (q i j)) (fun i => h₁ i j))
      cases rule
      · exact hmaxmin
      · exact hminmax
      · exact (hmaxmin.add hminmax).div_const 2
    exact h
  have hhom (p : E) (t : ℝ) (ht : 0≤t) : σ (t • p)=t*σ p := by
    change symbol q rule (t • (p:Space d))=t*symbol q rule p
    exact symbol_homogeneous q rule p ht
  have hz (p : E) (hp : ‖p‖=1) (hz : σ p=0) : ∃ _ : Unit, 0<(0:ℝ) := by
    have hp₀ : (p:Space d)≠0 := by
      intro he
      change ‖(p:Space d)‖=1 at hp
      rw [he,norm_zero] at hp
      norm_num at hp
    exact (visit_symbol_signed q g rule p p.property hp₀ hvisit hz).elim
  obtain ⟨R,hR,h⟩ := compact_escape_cover σ (fun (_ : Unit) (_ : E) => (0:ℝ)) hcont
    (fun _ => continuous_const) hhom (fun _ _ _ _ => by ring) hz K 1
  refine ⟨R,hR,?_⟩
  intro p hp hσ
  by_contra! hnorm
  obtain ⟨_,h'⟩ := h (⟨p,hp⟩:E) hnorm hσ
  norm_num at h'

end
end FiniteRange.Games
