import FiniteRange.Games.SpatialRecurrence

/-! C7: combine the two actual translated critical rectangle tests along
any diverging even scale m≤n. This is the recurrence bridge to the
deterministic error estimates for both evaluations. -/

open Filter Topology MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

theorem spatial_long_short_success (p : unitInterval) (w m : ℕ → ℕ)
    (hX10 : X10CriticalRectangles p w) (hX12 : X12CrossingUpper p w)
    (hX13 : X13SublinearWidth w) (hm : Tendsto m atTop atTop)
    (hmn : ∀ n, m n ≤ n) (he : ∀ n, Even (m n:ℤ)) {L : ℕ} (hL : 2<L)
    {ω : ℝ} (hω : 0 < ω) :
    ∀ᵐ field ∂bondLaw PlaneSite p, ∀ᶠ n : ℕ in atTop,
      (∃ z : PlaneSite, z.2=0 ∧ 0 ≤ z.1 ∧ (z.1:ℝ) ≤ ω*n ∧
        LongTest (shiftBond z field) (stripOffset (w (m n))) (roundedWidth (w (m n))) (m n) L) ∧
      (∃ z : PlaneSite, z.2=0 ∧ 0 ≤ z.1 ∧ (z.1:ℝ) ≤ ω*n ∧
        ShortTest (shiftBond z field) (stripOffset (w (m n))) (roundedWidth (w (m n))) (m n) L) := by
  let a := fun n => (stripOffset (w (m n)):ℤ)
  let W := fun n => roundedWidth (w (m n))
  let E := fun n => {field | LongTest field (a n) (W n) (m n) L}
  let F := fun n => {field | ShortTest field (a n) (W n) (m n) L}
  let S := fun n => longSupport (a n) (W n) (m n) L
  let U := fun n => shortSupport (a n) (W n) (m n) L
  have haW (n : ℕ) : a n ≤ (W n:ℤ) := by
    dsimp [a,W,stripOffset,roundedWidth]
    omega
  obtain ⟨c,hc,hprob⟩ := longTest_positive_probability p w hX10 hL
  obtain ⟨c',hc',hprob'⟩ := shortTest_positive_probability p w hX10 hX12 hL
  have hprobE : ∀ᶠ n in atTop, c ≤ (bondLaw PlaneSite p).real (E n) := by
    filter_upwards [hm.eventually hprob] with n hn
    exact hn (he n)
  have hprobF : ∀ᶠ n in atTop, c' ≤ (bondLaw PlaneSite p).real (F n) := by
    filter_upwards [hm.eventually hprob'] with n hn
    exact hn (he n)
  have hS : ∀ᶠ n in atTop, ∀ b ∈ S n, |transverse b.1| ≤ 2*(W n:ℤ) :=
    Eventually.of_forall fun n b hb => (longSupport_transverse (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) hb).trans (by linarith [haW n])
  have hU : ∀ᶠ n in atTop, ∀ b ∈ U n, |transverse b.1| ≤ 2*(W n:ℤ) :=
    Eventually.of_forall fun n b hb => (shortSupport_transverse (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) hb).trans (by linarith [haW n])
  have hlong := spatial_trials_eventually p w m hX10.width_tendsto hm hmn hX13 hω E S hc
    (fun n => LongTest_readsOnly _ _ _ _) hprobE hS
  have hshort := spatial_trials_eventually p w m hX10.width_tendsto hm hmn hX13 hω F U hc'
    (fun n => ShortTest_readsOnly _ _ _ _) hprobF hU
  filter_upwards [hlong,hshort] with field hl hs
  filter_upwards [hl,hs,(hX10.width_tendsto.comp hm).eventually (eventually_ge_atTop 4)] with n hn hn' hw
  change 4 ≤ w (m n) at hw
  have hW : 0 < W n := by dsimp [W,roundedWidth]; omega
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj⟩ := hn'
  exact ⟨⟨trialCenter (W n) _ i,rfl,Int.natCast_nonneg _,trialCenter_in_interval hω.le hW i,hi⟩,
    ⟨trialCenter (W n) _ j,rfl,Int.natCast_nonneg _,trialCenter_in_interval hω.le hW j,hj⟩⟩

end
end FiniteRange.Games.Counterexample
