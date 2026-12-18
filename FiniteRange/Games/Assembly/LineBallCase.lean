import FiniteRange.Games.Assembly.LineCaseContradiction
import FiniteRange.Games.Assembly.LineContactIteration

/-! L8/L9 cases where all sites of a tested dependence interval satisfy
the cutoff. Covers both-sided heights, and right-only patched or cut
heights. The inner controlled relation may be the union of both orders. -/
open Set
namespace FiniteRange.Games
noncomputable section
namespace Game

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Compose a radial height estimate on the tested sides with the
one-turn contact and the retained boundary conditions. -/
theorem ball_contact_case (G : Game ℤ I J) (rule : Rule) (W : ℤ→ℝ) (L : Set ℤ) (both : Bool)
    {D A r J₀ C₀ E₀ c k₁ R window : ℝ} {k : ℤ}
    (hD : 0<D) (hJ₀ : 0<J₀) (hC₀ : 0≤C₀) (hk : 1≤k) (hkr : 2*(k:ℝ)≤r/J₀)
    (_hr : 0<r) (hrwindow : r≤window) (hwindow : window≤R) (hinner : (A+1)*r<R) (hk₁ : k₁≤c)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hW : ∀ x, 0≤W x) (hL : ∀ x, both=true ∨ k≤x → x∈L)
    (hrad : ∀ x, both=true ∨ k≤x → |(x:ℝ)|≤window → W x≤C₀*(|(x:ℝ)|+E₀))
    (hcontact : ∀ x, both=true ∨ k≤x → |(x:ℝ)|≤R → W x<R → G.S rule W x≤W x-c)
    (hleft : ∀ x∈L, both=false → x<k → G.S rule W x+k₁≤W x)
    (hclosure : ∀ x∈L, (both=false ∧ x<k) ∨ (|(x:ℝ)|≤r ∧ W x≤(A+1)*r) →
      ∀ y, G.ControlledSuccessor rule W x y → y∈L)
    (hscale : ∀ l : ℝ, r/J₀≤l → l≤J₀*r →
      let t := ⌊l/(32*D)⌋₊
      D*t≤l/4 ∧ l+D*t≤window ∧ C₀*(l+D*t+E₀)<R) :
    Nonempty (LineContactCase G rule D A r J₀ C₀ E₀ c k₁ k) := by
  refine ⟨⟨W,L,both,hW,hL,fun x hx hxr => hrad x hx (hxr.trans hrwindow),?_,?_,hclosure⟩⟩
  · intro x hx hband _
    have hlo : r/J₀≤|(x:ℝ)| := (div_le_iff₀ hJ₀).mpr (by simpa [DiscreteBand,Real.norm_eq_abs,mul_comm] using hband.1)
    have hhi : |(x:ℝ)|≤J₀*r := by simpa [DiscreteBand,Real.norm_eq_abs] using hband.2
    let t := ⌊|(x:ℝ)|/(32*D)⌋₊
    obtain ⟨htD,htw,htW⟩ := hscale _ hlo hhi
    apply G.contact_iterate_ball rule hD.le hmove W t x
    intro y hy
    have hclose : |(y:ℝ)-(x:ℝ)|≤D*t := by
      rw [dist_comm,hdist,Int.cast_sub] at hy
      exact hy
    have hyabs : |(y:ℝ)|≤|(x:ℝ)|+D*t := by linarith [abs_sub_abs_le_abs_sub (y:ℝ) (x:ℝ)]
    have hside : both=true ∨ k≤y := by
      rcases hx with h |hx0
      · exact Or.inl h
      · have hx0' : 0≤(x:ℝ) := by exact_mod_cast hx0
        change D*t≤|(x:ℝ)|/4 at htD
        have hh := hkr.trans hlo
        rw [abs_of_nonneg hx0'] at hh htD
        have hk' : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
        exact Or.inr (by exact_mod_cast (show (k:ℝ)≤y by linarith [(abs_le.mp hclose).1]))
    apply hcontact y hside ((hyabs.trans htw).trans hwindow)
    exact (hrad y hside (hyabs.trans htw)).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith : |(y:ℝ)|+E₀≤|(x:ℝ)|+D*t+E₀) hC₀).trans_lt htW)
  intro x hx hh
  rcases hh with h |⟨hxb,hWb⟩
  · exact hleft x hx h.1 h.2
  by_cases hside : both=true ∨ k≤x
  · have h := hcontact x hside (hxb.trans (hrwindow.trans hwindow)) (hWb.trans_lt hinner)
    linarith
  · have hbf : both=false := by cases h : both; rfl; exact (hside (Or.inl h)).elim
    exact hleft x hx hbf (lt_of_not_ge (fun h => hside (Or.inr h)))

end Game
end
end FiniteRange.Games
