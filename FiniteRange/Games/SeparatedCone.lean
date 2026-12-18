import FiniteRange.Games.EscapeCover
import FiniteRange.Games.SpanProjection
import FiniteRange.Games.Tilt
import FiniteRange.Games.Criteria

/-! S5: the separated-sign array has actual pair directions at all
unit zeros of its symbol in the move span. Compactness gives a common
positive cone loss whenever the tilt is large and the symbol bounded. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ}

theorem signed_projection_exists (p : Site d →+ ℝ) (u : Site d) :
    ∃ i : Bool, p (signed u i)=|p u| := by
  by_cases h : 0≤p u
  · exact ⟨true,by simp [signed,abs_of_nonneg h]⟩
  · exact ⟨false,by simp [signed,map_neg,abs_of_neg (lt_of_not_ge h)]⟩

theorem separated_cone_zero (u v : Site d) (rule : Rule) (p : Space d)
    (hp : p∈moveSpan (separatedMoves u v)) (hp₀ : p≠0) (hz : symbol (separatedMoves u v) rule p=0) :
    ∃ i j : Bool, 0<linearPotential p (separatedMoves u v i j) ∧
      linearPotential p (separatedMoves u v (!i) j)=0 := by
  have hsymbol : symbol (separatedMoves u v) rule p=|linearPotential p u|-|linearPotential p v| :=
    separated_symbol u v (linearPotential p) rule
  have he : |linearPotential p u|=|linearPotential p v| := by linarith
  have hn : 0< |linearPotential p u| := by
    by_contra! h
    have hu : linearPotential p u=0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    have hv : linearPotential p v=0 := abs_eq_zero.mp (by rw [← he,hu,abs_zero])
    obtain ⟨i,j,hij⟩ := moveSpan_nonzero_projection (separatedMoves u v) p hp hp₀
    cases i <;> cases j <;> simp [separatedMoves,signed,map_add,map_neg,hu,hv] at hij
  obtain ⟨i,hi⟩ := signed_projection_exists (linearPotential p) u
  obtain ⟨j,hj⟩ := signed_projection_exists (linearPotential p) v
  have hin : signed u (!i)= -signed u i := by cases i <;> simp [signed]
  refine ⟨i,j,?_,?_⟩
  · rw [separatedMoves,map_add,hi,hj]
    linarith
  · rw [separatedMoves,hin,map_add,map_neg,hi,hj]
    linarith

theorem linearPotential_continuous_slope (x : Site d) :
    Continuous (fun p : Space d => linearPotential p x) := by
  change Continuous (fun p : Space d => ⟪p,embed x⟫)
  exact continuous_id.inner continuous_const

theorem separated_cone_cover (u v : Site d) (rule : Rule) (K L : ℝ) :
    ∃ R : ℝ, 0<R ∧ ∀ p : Space d, p∈moveSpan (separatedMoves u v) →
      R≤‖p‖ → |symbol (separatedMoves u v) rule p|≤K →
      ∃ i j : Bool, L≤linearPotential p (separatedMoves u v i j)-
        |linearPotential p (separatedMoves u v (!i) j)| := by
  let E := ↥(moveSpan (separatedMoves u v))
  let σ : E → ℝ := fun p => symbol (separatedMoves u v) rule p
  let loss : Bool×Bool → E → ℝ := fun a p =>
    linearPotential (p:Space d) (separatedMoves u v a.1 a.2)-
      |linearPotential (p:Space d) (separatedMoves u v (!a.1) a.2)|
  have hσ : Continuous σ := by
    have h : σ=fun p : E => |linearPotential (p:Space d) u|-|linearPotential (p:Space d) v| := by
      funext p
      exact separated_symbol u v (linearPotential (p:Space d)) rule
    rw [h]
    exact ((linearPotential_continuous_slope u).comp continuous_subtype_val).abs.sub
      ((linearPotential_continuous_slope v).comp continuous_subtype_val).abs
  have hl (a : Bool×Bool) : Continuous (loss a) :=
    ((linearPotential_continuous_slope _).comp continuous_subtype_val).sub
      ((linearPotential_continuous_slope _).comp continuous_subtype_val).abs
  have hσhom (p : E) (t : ℝ) (ht : 0≤t) : σ (t • p)=t*σ p := by
    change symbol (separatedMoves u v) rule (t • (p:Space d))=t*symbol (separatedMoves u v) rule p
    exact symbol_homogeneous (separatedMoves u v) rule p ht
  have hhom (a : Bool×Bool) (p : E) (t : ℝ) (ht : 0≤t) : loss a (t • p)=t*loss a p := by
    have h (x : Site d) : linearPotential ((t • p:E):Space d) x=t*linearPotential (p:Space d) x := by
      change ⟪t • (p:Space d),embed x⟫=t*⟪(p:Space d),embed x⟫
      exact real_inner_smul_left _ _ _
    simp only [loss,h,abs_mul,abs_of_nonneg ht]
    ring
  have hzero (p : E) (hp : ‖p‖=1) (hz : σ p=0) : ∃ a : Bool×Bool, 0<loss a p := by
    have hp₀ : (p:Space d)≠0 := by
      intro h
      change ‖(p:Space d)‖=1 at hp
      rw [h,norm_zero] at hp
      norm_num at hp
    obtain ⟨i,j,hi,hj⟩ := separated_cone_zero u v rule p p.property hp₀ hz
    exact ⟨(i,j),by dsimp [loss]; rw [hj,abs_zero,sub_zero]; exact hi⟩
  obtain ⟨R,hR,h⟩ := compact_escape_cover σ loss hσ hl hσhom hhom hzero K L
  refine ⟨R,hR,?_⟩
  intro p hp hnorm hsymbol
  obtain ⟨⟨i,j⟩,hij⟩ := h (⟨p,hp⟩:E) hnorm hsymbol
  exact ⟨i,j,hij⟩

end
end FiniteRange.Games
