import FiniteRange.Shared.FinalCover
import FiniteRange.Shared.Interpolate

/-! G3. Once the initial-scale contact probability is small at arbitrarily
large scales, the upper threshold at p cannot exceed c. -/
open Filter Set MeasureTheory Metric ProbabilityTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d l : ℕ} {M P c u ρ : ℝ} {p q : Space d}
  {b : Ω → ℝ → Space d → Space d → ℝ} {H : Ω → Hamiltonian d}

def contactProb (μ : Measure Ω) (b : Ω → ℝ → Space d → Space d → ℝ)
    (M P c u : ℝ) (q : Space d) (s : ℝ) (i : ℕ) : ℝ :=
  μ.real (contactEvent b M P (M*hjScale s i) (contactSlope u i) c q 0)

theorem contact_decay (hl : l ≠ 0) (hM : 1 ≤ M) (hu : 0 < u) (hq : ‖q‖ ≤ P)
    (h : AffineLaw μ (fun ξ t x ω => b ω t x ξ))
    (hc : levelU μ hl (fun ξ t x ω => b ω t x ξ) q < c)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (hlocal : ∀ s > 0, ∀ i a, MeasurableSet[restrictionSigma H (closedBall a (2*(M*s)))]
      (contactEvent b M P (M*s) (contactSlope u i) c q a))
    (hstat : ∀ s > 0, ∀ i a, μ.real (contactEvent b M P (M*s) (contactSlope u i) c q a) =
      μ.real (contactEvent b M P (M*s) (contactSlope u i) c q 0))
    (hw : ∀ s > 0, ∀ a, μ.real (slopeEvent b (M*s) c s q a) =
      μ.real (slopeEvent b (M*s) c s q 0))
    (hi : ∃ᶠ s in atTop, (2*coverBase d^2)*contactProb μ b M P c u q s 0 ≤ 1/2) :
    ∃ s ≥ (1:ℝ), Rapid atTop (fun i => Real.log (hjScale s i)^l)
      (contactProb μ b M P c u q s) := by
  have hM0 := zero_lt_one.trans_le hM
  have ht := hj_contact_decay (coverBase_gt d).le hl
    (slope_tail hl hM0.le h hc) (fun _ => measureReal_nonneg)
  obtain ⟨s,hs,h1,hr,hstep⟩ := (hi.and_eventually
    ((eventually_ge_atTop 1).and ((eventually_gt_atTop ρ).and ht))).exists
  have hs0 := zero_lt_one.trans_le h1
  refine ⟨s,h1,hstep _ (fun _ => measureReal_nonneg) hs ?_⟩
  intro i
  have hsi := scale_pos hs0 i
  have hr' : ρ < M * hjScale s i :=
    (hr.trans_le ((scale_strict hs0).monotone (Nat.zero_le i))).trans_le
      (le_mul_of_one_le_left hsi.le hM)
  unfold contactProb
  rw [hjScale]
  exact contact_step i hM0 hsi hu hq hr' hdep (hlocal _ hsi i) (hstat _ hsi i) (hw _ hsi)

theorem upper_of_decay (hl : l ≠ 0) (hM : 1 ≤ M)
    (h : AffineLaw μ (fun ξ t x ω => b ω t x ξ))
    (hstat : ∀ s > 0, ∀ i a, μ.real (contactEvent b M P (M*s) (contactSlope u i) c q a) =
      μ.real (contactEvent b M P (M*s) (contactSlope u i) c q 0))
    (hdec : ∃ s ≥ (1:ℝ), Rapid atTop (fun i => Real.log (hjScale s i)^l)
      (contactProb μ b M P c u q s))
    {C : ℝ} (hC : 0 < C)
    (hwit : ∀ ω t η R, 0 < t → 0 < η → 0 ≤ R → R < η*t/C → c+η < b ω t 0 p →
      ∀ i, ∃ y, ‖y‖ ≤ M*t ∧ ContactAt (b ω) M P R (contactSlope u i) c q y) :
    levelU μ hl (fun ξ t x ω => b ω t x ξ) p ≤ c := by
  obtain ⟨s,hs,hr⟩ := hdec
  have hM0 := zero_lt_one.trans_le hM
  have hs0 := zero_lt_one.trans_le hs
  apply le_of_forall_pos_le_add
  intro η hη
  let G := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  apply (h.bounded_origin G p).upper_le
  rw [G.upper_iff μ]
  change LogTail l (fun t => μ.real {ω | c+η < b ω t 0 p})
  refine contact_tail hs hl (fun _ => measureReal_nonneg) hr
    (show 0 < (2*M*(d+1 : ℝ)+1)^d by positivity) d ?_
  filter_upwards [small_radius hC hη hM0, eventually_ge_atTop 1] with t ht ht1 i hi _
  have hR := one_le_mul_of_one_le_of_one_le hM
    (show 1 ≤ hjScale s i from hs.trans ((scale_strict hs0).monotone (Nat.zero_le i)))
  exact contact_cover hM ht1 hR (hstat _ (scale_pos hs0 i) i)
    (fun ω hb => hwit ω t η _ (zero_lt_one.trans_le ht1) hη
      (zero_le_one.trans hR) (ht _ hi) hb i)

end
end FiniteRange.HJ
