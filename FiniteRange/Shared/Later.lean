import FiniteRange.Shared.LogTail

/-! Uniform tail bounds from a dyadic slab estimate, for all later real times. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Shared
variable {l : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem LogTail.mono {f g : ℝ → ℝ} (hf : LogTail l f)
    (h : ∀ᶠ t in atTop, g t ≤ f t) : LogTail l g :=
  Rapid.mono hf h

theorem LogTail.finite_sum {ι : Type*} (hl : l ≠ 0) (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, LogTail l (f i)) : LogTail l (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show LogTail l (fun _ => 0) from
      fun _ _ => Eventually.of_forall fun _ => (exp_pos _).le)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Rapid.add (logPower_tendsto hl) (h i (by simp))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem LogTail.envelope {f : ℝ → ℝ} (hf : LogTail l f) :
    LogTail l (fun t => sSup (f '' Ici t)) := by
  intro A hA
  obtain ⟨t₀,h₀⟩ := eventually_atTop.mp (hf A hA)
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop 1] with t ht ht1
  refine csSup_le ⟨f t, mem_image_of_mem _ self_mem_Ici⟩ ?_
  rintro _ ⟨u,hu,rfl⟩
  exact (h₀ u (ht.trans hu)).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (log_nonneg ht1)
      (log_le_log (zero_lt_one.trans_le ht1) hu) _) (neg_nonpos.mpr hA.le)))

theorem LogTail.union_dyadic (hl : l ≠ 0) {E : ℝ → Set Ω}
    (h : LogTail l (fun t => μ.real (E t))) :
    LogTail l (fun t => μ.real (⋃ i : ℕ, E (2^i*t))) := by
  refine (h.dyadic hl (fun _ => measureReal_nonneg)).mono ?_
  filter_upwards [h.dyadic_estimate hl 1 one_pos] with t ht
  have hs := Summable.of_nonneg_of_le
    (fun i : ℕ => show 0 ≤ μ.real (E (2^i*t)) from measureReal_nonneg) ht
    ((summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right _)
  have hsum := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => measureReal_nonneg)).mp
  rw [hsum]
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact measure_iUnion_le _

theorem LogTail.later (hl : l ≠ 0) {E : ℝ → Set Ω}
    (h : LogTail l (fun t => μ.real {ω | ∃ s ∈ Icc t (2*t), ω ∈ E s})) :
    LogTail l (fun t => μ.real {ω | ∃ s ≥ t, ω ∈ E s}) := by
  let B := fun t => {ω | ∃ s ∈ Icc t (2*t), ω ∈ E s}
  refine (LogTail.union_dyadic (E := B) hl h).mono ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  refine measureReal_mono ?_ (measure_ne_top μ _)
  rintro ω ⟨s,hs,hω⟩
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div ht).mpr hs) (one_lt_two : (1:ℝ) < 2)
  refine mem_iUnion.mpr ⟨i,s,⟨(le_div_iff₀ ht).mp hi, ?_⟩,hω⟩
  rw [pow_succ] at hi'
  linarith [(div_lt_iff₀ ht).mp hi']

end FiniteRange.Shared
