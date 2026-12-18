import FiniteRange.Shared.TrialEvents
import FiniteRange.Shared.GameOscillation
import FiniteRange.Games.ScaleTests

/-! Theorem 1.2 and the simultaneous subsequence assertion. The only
percolation inputs are X10 and X12 with the same probability and widths. -/
open Filter MeasureTheory
namespace FiniteRange.Games.Counterexample

variable {p : unitInterval} {w : ℕ → ℕ}

theorem scale_tests (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (l : ℕ) (hl : 2 < l) : ScaleTests p l := by
  have hL : 2 < l^2 := by nlinarith
  obtain ⟨u,hu,hU⟩ := longTest_positive_probability p w h₁₀ hL
  obtain ⟨v,hv,hV⟩ := shortTest_positive_probability p w h₁₀ h₁₂ hL
  have hm := evenScale_tendsto (by omega : 0 < l)
  refine ⟨fun n => ↑(stripOffset (w (evenScale l n))),fun n => ↑(roundedWidth (w (evenScale l n))),
    ENNReal.ofReal u,ENNReal.ofReal v,(stripOffset_tendsto h₁₀.width_tendsto).comp hm,
    (ENNReal.ofReal_pos.mpr hu).ne',(ENNReal.ofReal_pos.mpr hv).ne',?_⟩
  filter_upwards [hm.eventually hU,hm.eventually hV] with n hn hn'
  have he : Even (evenScale l n : ℤ) := by
    simp only [evenScale,Nat.cast_mul,Nat.cast_ofNat]
    exact even_two_mul _
  exact ⟨Int.natCast_nonneg _,ENNReal.ofReal_le_of_le_toReal (hn he),
    ENNReal.ofReal_le_of_le_toReal (hn' he)⟩

theorem plane_endpoints (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (d : ℕ) : BothEndpoints (bondLaw (Site (d+2)) p) (game (planeJump d)) :=
  fun ν hν => from_scale_tests p d ν hν (scale_tests h₁₀ h₁₂)

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {d : ℕ}

structure CounterexampleAt (p : unitInterval) (G : BondField (Site d) → Game (Site d) I J) : Prop where
  iid : IidSiteVectors (bondLaw (Site d) p) (fun ω => (G ω).reward)
  bounded : ∀ ω x i j, 0 ≤ (G ω).reward x i j ∧ (G ω).reward x i j ≤ 1
  fixed : ∃ q : I → J → Site d, ∀ ω x i j, (G ω).next x i j = x + q i j
  steps : ∀ ω (k : Fin d) x, (∃ i j, (G ω).next x i j = x + coordinateStep k) ∧
    (∃ i j, (G ω).next x i j = x - coordinateStep k)
  oscillation : ∀ᵐ ω ∂bondLaw (Site d) p, Oscillates (G ω)
  subsequences : BothEndpoints (bondLaw (Site d) p) G
  no_convergence : ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop → ∀ x rule e f,
    ¬ TendstoInMeasure (bondLaw (Site d) p) (fun j ω => evaluate (G ω) rule (ν j) x e) atTop f

theorem planar_nonconvergence (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w) :
    Fintype.card Row = 4 ∧ Fintype.card Column = 8 ∧ CounterexampleAt p planarGame := by
  have h : BothEndpoints (bondLaw (Site 2) p) planarGame := plane_endpoints h₁₀ h₁₂ 0
  exact ⟨by decide,by decide,planarGame_iid p,payment_bounds,⟨displacement (planeJump 0),
    fun _ _ _ _ => rfl⟩,planarGame_all_signed_steps,
    h.oscillates (fun ω x r _ hn => average_range _ ω r hn x)
      (fun ω x r _ ht ht' => discount_range _ ω r ht ht' x),h,h.no_limit⟩

def paddedStep (n : ℕ) : Option Row → Column ⊕ ExtraAction n → Site (n+2)
  | none, .inl _ => 0
  | none, .inr a => extraJump a
  | some i, .inl j => displacement (planeJump n) i j
  | some i, .inr _ => displacement (planeJump n) i (false,false,false)

theorem game_nonconvergence (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (n : ℕ) : CounterexampleAt p (extendedGame n) := by
  have h : BothEndpoints (bondLaw (Site (n+2)) p) (extendedGame n) := by
    intro ν hν
    filter_upwards [plane_endpoints h₁₀ h₁₂ n ν hν] with ω hω
    exact ⟨commonLimit_pad hω.1,commonLimit_pad hω.2⟩
  refine ⟨extendedGame_iid n p,extendedGame_reward_range n,⟨paddedStep n,?_⟩,
    extendedGame_all_signed_steps n,h.oscillates ?_ ?_,h,h.no_limit⟩
  · intro ω x i j
    cases i <;> cases j
    · exact (add_zero x).symm
    all_goals rfl
  · intro ω x rule k hk
    simp only [Game.average, Game.total, extendedGame_evaluation n ω rule zero_le_one]
    exact average_range (planeJump n) ω rule hk x
  intro ω x rule r hr hr'
  rw [extendedGame_discount n ω rule hr.le]
  exact discount_range (planeJump n) ω rule hr hr' x

end FiniteRange.Games.Counterexample
