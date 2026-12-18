import FiniteRange.Shared.Later
import FiniteRange.Shared.GameRate
import Mathlib.MeasureTheory.Integral.Indicator

/-! L8. Pass from errors at one integer time to errors over all
later integer times. The zeroth power uses almost sure convergence,
and positive powers use a union on dyadic intervals. -/
open scoped ENNReal
open MeasureTheory Filter Topology Set Real FiniteRange.Shared
namespace FiniteRange.Games
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem line_vanishing_error (E : ℝ→Set Ω)
    (hm : ∀ t, MeasurableSet (E t)) (ha : ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, ω∉E t) :
    LogTail 0 (fun t => μ.real (E t)) := by
  have h : Tendsto (fun t => μ (E t)) atTop (𝓝 0) := by
    rw [← measure_empty (μ:=μ)]
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty hm ?_
    filter_upwards [ha] with ω hw
    exact hw.mono fun _ hh => iff_of_false hh (notMem_empty _)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  intro A _
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞).toReal < exp (-A) by
    simpa using exp_pos (-A)))] with R hR
  rw [pow_zero,mul_one]; exact hR.le

theorem line_later_power (E : ℕ→Set Ω) (i : ℕ)
    (h : (TailKind.strong i).small atTop Nat.cast (fun n => μ.real (E n))) :
    LogTail (i+1) (fun R => μ.real {ω | ∃ n : ℕ, R≤n ∧ ω∈E n}) := by
  let f := fun R : ℝ => μ.real (E ⌈R⌉₊)
  have hf : LogTail (i+1) f := by
    rw [TailKind.strong_iff] at h
    intro A hA
    filter_upwards [eventually_ge_atTop 1,tendsto_nat_ceil_atTop.eventually (h A hA)] with r hr hh
    exact hh.trans (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀
      (log_nonneg hr) (log_le_log (zero_lt_one.trans_le hr) (Nat.le_ceil r)) _) (neg_nonpos.mpr hA.le)))
  let g := fun t => sSup (f '' Ici t)
  have hg (t : ℝ) (n : ℕ) (hn : t≤n) : μ.real (E n)≤g t := by
    have hb : BddAbove (f '' Ici t) := ⟨1,by rintro _ ⟨s,_,rfl⟩; exact measureReal_le_one⟩
    simpa only [f,Nat.ceil_natCast] using le_csSup hb (mem_image_of_mem f (show (n:ℝ)∈Ici t from hn))
  have hg₀ (t) : 0≤g t := measureReal_nonneg.trans (hg t _ (Nat.le_ceil t))
  let F := fun u : ℝ => {ω | ∃ n : ℕ, u=(n:ℝ) ∧ ω∈E n}
  have hh : LogTail (i+1) (fun R => μ.real {ω | ∃ u∈Icc R (2*R), ω∈F u}) := by
    apply (hf.envelope.polynomial (Nat.succ_ne_zero i) hg₀ (C:=3) (by norm_num) one_pos.le).mono
    filter_upwards [eventually_ge_atTop 1] with R hR
    let S := Finset.Icc ⌈R⌉₊ ⌊2*R⌋₊
    have hs : {ω | ∃ u∈Icc R (2*R), ω∈F u} ⊆ ⋃ n∈S,E n := by
      rintro ω ⟨_,⟨hl,hu⟩,n,rfl,hw⟩
      exact mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hl,Nat.le_floor hu⟩) hw
    have hc : (S.card:ℝ)≤3*R := by
      have hb : S.card≤⌊2*R⌋₊+1 := by rw [show S=Finset.Icc ⌈R⌉₊ ⌊2*R⌋₊ by rfl,Nat.card_Icc]; omega
      have hb' : (S.card:ℝ)≤⌊2*R⌋₊+1 := by exact_mod_cast hb
      linarith only [hb',hR,Nat.floor_le (show 0≤2*R by linarith)]
    refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le S E).trans ?_)
    refine (Finset.sum_le_sum (s:=S) (fun n hn => hg R n
      (Nat.ceil_le.mp (Finset.mem_Icc.mp hn).1))).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,rpow_one]
    exact mul_le_mul_of_nonneg_right hc (hg₀ R)
  apply (LogTail.later (E:=F) (Nat.succ_ne_zero i) hh).mono
  exact Eventually.of_forall fun R => measureReal_mono (by
    rintro ω ⟨n,hn,hw⟩
    exact ⟨n,hn,n,rfl,hw⟩)

end FiniteRange.Games
