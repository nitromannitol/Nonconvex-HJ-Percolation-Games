import FiniteRange.Games.Assembly.SpatialPairs

/-! The two endpoint witnesses on the first axis belong to the Euclidean
ball of the required radius in every dimension. Extra actions preserve
the two evaluations. -/
open MeasureTheory Filter
namespace FiniteRange.Games.Counterexample
variable {p : unitInterval} {w : ℕ → ℕ} {d : ℕ}
  {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def BallPairs (G : Game (Site d) I J) :=
  ∀ r > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    (∃ x, ‖embed x‖ ≤ r*n ∧ NearEndpoint G n 1 ε x) ∧
    (∃ x, ‖embed x‖ ≤ r*n ∧ NearEndpoint G n (1/2) ε x)

theorem first_axis_norm (d : ℕ) (z : PlaneSite) (hz : z.2 = 0) (h : 0 ≤ z.1) :
    ‖embed (joinPlane d z 0)‖ = (z.1:ℝ) := by
  have he : embed (joinPlane d z 0) = EuclideanSpace.single (firstCoordinate d) (z.1:ℝ) := by
    ext i
    rw [PiLp.single_apply]
    change ((joinPlane d z 0 i:ℤ):ℝ) = _
    by_cases hi : i = firstCoordinate d
    · subst i
      simp [joinPlane,firstCoordinate]
    have hn : i.val ≠ 0 := fun hi' => hi (Fin.ext hi')
    simp [joinPlane,hn,hi,hz]
  rw [he,PiLp.norm_single,Real.norm_of_nonneg (by exact_mod_cast h)]

theorem plane_ball_pairs (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (d : ℕ) :
    ∀ᵐ ω ∂bondLaw (Site (d+2)) p, BallPairs (game (planeJump d) ω) := by
  have h := spatial_pairs h₁₀ h₁₂ h₁₃
  rw [← planeRestriction_law d 0 p] at h
  have hm : Measurable (planeRestriction d 0) :=
    measurable_pi_lambda _ fun z => measurable_pi_apply (joinPlane d z 0)
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with ω hω
  intro r hr ε hε
  filter_upwards [hω r hr ε hε] with n hn
  have transfer (a : ℝ) (ha : Found (planeRestriction d 0 ω) n r ε a) :
      ∃ x, ‖embed x‖ ≤ r*n ∧ NearEndpoint (game (planeJump d) ω) n a ε x := by
    obtain ⟨z,hz,hz',hb,ht⟩ := ha
    refine ⟨joinPlane d z 0,by rwa [first_axis_norm d z hz hz'],?_⟩
    intro rule e
    rw [plane_eval,extraPart_joinPlane,planePart_joinPlane]
    exact ht rule e
  exact ⟨transfer _ hn.1,transfer _ hn.2⟩

theorem planar_ball_pairs (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) :
    ∀ᵐ ω ∂bondLaw (Site 2) p, BallPairs (planarGame ω) :=
  plane_ball_pairs h₁₀ h₁₂ h₁₃ 0

theorem extended_ball_pairs (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (d : ℕ) :
    ∀ᵐ ω ∂bondLaw (Site (d+2)) p, BallPairs (extendedGame d ω) := by
  filter_upwards [plane_ball_pairs h₁₀ h₁₂ h₁₃ d] with ω hω
  intro r hr ε hε
  filter_upwards [hω r hr ε hε] with n hn
  have transfer (x : Site (d+2)) (a : ℝ) (h : NearEndpoint (game (planeJump d) ω) n a ε x) :
      NearEndpoint (extendedGame d ω) n a ε x := by
    intro rule e
    cases e with
    | false =>
      simp only [evaluate,Game.average,Game.total,extendedGame_evaluation d ω rule zero_le_one]
      exact h rule false
    | true =>
      rw [evaluate,extendedGame_discount _ _ _ (by positivity)]
      exact h rule true
  obtain ⟨⟨x,hx,h⟩,⟨y,hy,h'⟩⟩ := hn
  exact ⟨⟨x,hx,transfer x _ h⟩,⟨y,hy,transfer y _ h'⟩⟩

end FiniteRange.Games.Counterexample
