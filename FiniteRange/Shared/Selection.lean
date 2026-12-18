import FiniteRange.Shared.Convergence

/-! HJ G4 and Games H9 environment selection. Use a single future low observation after any
prescribed time, on the same outcome as the current high value and good tests. -/
open Filter MeasureTheory Set Topology
namespace FiniteRange.Shared

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Filter ι} [F.NeBot] {R : Rate F} {X : ι × Ω → ℝ} {a b c : ℝ}

omit [F.NeBot] in
theorem Rate.of_ae (R : Rate F) {P : Ω → Prop} (h : ∀ᵐ ω ∂μ, P ω) :
    ∀ᶠ z in R.good μ, P z.2 := by
  rw [ae_iff,← measureReal_eq_zero_iff] at h
  rw [R.eventually_iff μ (P := fun _ ω => P ω)]
  simpa only [h] using R.zero

theorem ae_future_low (h : Tendsto X ((vanishing F).good μ) (𝓝 a))
    (hab : a < b) {Q : ι → Prop} (hQ : ∀ᶠ t in F, Q t) :
    ∀ᵐ ω ∂μ, ∃ t, Q t ∧ X (t,ω) < b := by
  have he := (h.eventually (gt_mem_nhds hab))
  have hs := ((vanishing F).eventually_iff μ (P := fun t ω => X (t,ω) < b)).mp he
  rw [ae_iff,← measureReal_eq_zero_iff]
  refine le_antisymm ?_ measureReal_nonneg
  by_contra hn
  have hp := lt_of_not_ge hn
  obtain ⟨t,ht,hq⟩ := ((hs _ hp).and hQ).exists
  exact ht.not_ge (measureReal_mono (fun ω hw h' => hw ⟨t,hq,h'⟩))

theorem ae_frequent_low {Y : ℝ × Ω → ℝ}
    (h : Tendsto Y ((vanishing atTop).good μ) (𝓝 a)) (hab : a < b) :
    ∀ᵐ ω ∂μ, ∃ᶠ t : ℝ in atTop, Y (t,ω) < b := by
  have he : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ t : ℝ, n ≤ t ∧ Y (t,ω) < b :=
    ae_all_iff.mpr fun n => ae_future_low h hab (eventually_ge_atTop (n:ℝ))
  filter_upwards [he] with ω hω
  refine frequently_atTop.mpr fun t => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt t
  obtain ⟨s,hs,h'⟩ := hω n
  exact ⟨s,hn.le.trans hs,h'⟩

omit [F.NeBot] in
theorem high_environment (hx : TailBound (R.good μ) X) (hc : c < upper (R.good μ) X)
    {P : ι → Ω → Prop} (he : ∀ᶠ z in R.good μ, P z.1 z.2) :
    ∃ᶠ t in F, ∃ ω, c < X (t,ω) ∧ P t ω := by
  intro hn
  apply hc.not_ge
  apply hx.upper_le
  filter_upwards [he,R.of_eventually μ (P := fun t _ => ¬ ∃ ω, c < X (t,ω) ∧ P t ω)
    (hn.mono fun _ h _ => h)] with z hz h
  exact le_of_not_gt fun ht => h ⟨z.2,ht,hz⟩

end FiniteRange.Shared
