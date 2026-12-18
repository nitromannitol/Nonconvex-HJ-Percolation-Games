import FiniteRange.Games.Assembly.LineLocalConcentration
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! L9. A finite maximum of interval sums is a bounded local functional.
A summable positive-sum tail bounds its mean uniformly in the truncation
length, ensures finiteness of every full peak, and controls truncation
failure. -/
open ProbabilityTheory Filter MeasureTheory Set
open scoped ENNReal BigOperators
namespace FiniteRange.Games
noncomputable section

def truncatedLinePeak (right : Bool) (F : ℤ→ℝ) (L : ℕ) (z : ℤ) : ℝ :=
  finiteMax fun n : Fin (L+1) => lineExcessSum right F n.val z

theorem lineExcessSum_bound (right : Bool) (F : ℤ→ℝ) {B : ℝ}
    (_hB : 0≤B) (hf : ∀ x, |F x|≤B) (n : ℕ) (z : ℤ) :
    |lineExcessSum right F n z|≤B*n := by
  rw [lineExcessSum_eq_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => hf (intervalPoint right z i))).trans_eq (by simp; ring))

theorem truncatedLinePeak_nonneg (right : Bool) (F : ℤ→ℝ) (L : ℕ) (z : ℤ) :
    0≤truncatedLinePeak right F L z := by
  have hh := le_finiteMax (fun n : Fin (L+1) => lineExcessSum right F n.val z) 0
  cases right <;> simpa [truncatedLinePeak,lineExcessSum,rightIntervalSum,leftIntervalSum] using hh

theorem truncatedLinePeak_bound (right : Bool) (F : ℤ→ℝ) {B : ℝ}
    (hB : 0≤B) (hf : ∀ x, |F x|≤B) (L : ℕ) (z : ℤ) :
    0≤truncatedLinePeak right F L z ∧ truncatedLinePeak right F L z≤B*L := by
  refine ⟨truncatedLinePeak_nonneg right F L z,finiteMax_le _ _ fun n => ?_⟩
  exact (le_abs_self _).trans ((lineExcessSum_bound right F hB hf n.val z).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show n.val≤L by omega)) hB))

theorem truncatedLinePeak_exact (right : Bool) (F : ℤ→ℝ) (L : ℕ) (z : ℤ)
    (hno : ∀ n>L, lineExcessSum right F n z≤0) :
    BddAbove (Set.range fun n => lineExcessSum right F n z) ∧
      lineExcessPeak right F z=truncatedLinePeak right F L z := by
  let Y := truncatedLinePeak right F L z
  have hY := truncatedLinePeak_nonneg right F L z
  have hh (n : ℕ) : lineExcessSum right F n z≤Y := by
    by_cases hn : n≤L
    · exact le_finiteMax (fun m : Fin (L+1) => lineExcessSum right F m.val z) (⟨n,by omega⟩ : Fin (L+1))
    · exact (hno n (by omega)).trans hY
  have hb : BddAbove (Set.range fun n => lineExcessSum right F n z) :=
    ⟨Y,by rintro _ ⟨n,rfl⟩; exact hh n⟩
  have he : lineExcessPeak right F z=sSup (Set.range fun n => lineExcessSum right F n z) := by cases right <;> rfl
  rw [he]
  refine ⟨hb,le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨n,rfl⟩; exact hh n)) ?_⟩
  let n := argmax fun n : Fin (L+1) => lineExcessSum right F n.val z
  exact le_csSup hb ⟨n.val,rfl⟩

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [MeasurableSpace Ω] in
theorem truncatedLinePeak_local (g : Ω→PayoffField ℤ I J) {r : ℝ}
    (F : Ω→ℤ→ℝ) (hF : ∀ x, Measurable[restrictionSigma g (lineNeighborhood r x)] (fun ω => F ω x))
    (right : Bool) (L : ℕ) (z : ℤ) :
    Measurable[restrictionSigma g (lineNeighborhood (r+L) z)]
      (fun ω => truncatedLinePeak right (F ω) L z) := by
  letI : MeasurableSpace Ω := restrictionSigma g (lineNeighborhood (r+L) z)
  apply measurable_finiteMax (f := fun n : Fin (L+1) => fun ω => lineExcessSum right (F ω) n.val z)
  intro n
  simp_rw [lineExcessSum_eq_sum]
  apply Finset.measurable_sum
  intro i hi
  have hi' : i<n.val := Finset.mem_range.mp hi
  apply (hF (intervalPoint right z i)).mono _ le_rfl
  apply restrictionSigma_subset
  intro y hy
  change |((y-intervalPoint right z i:ℤ):ℝ)|≤r at hy
  change |((y-z:ℤ):ℝ)|≤r+(L:ℝ)
  have hh := abs_add_le ((y-intervalPoint right z i:ℤ):ℝ) ((intervalPoint right z i-z:ℤ):ℝ)
  have he : ((y-intervalPoint right z i:ℤ):ℝ)+((intervalPoint right z i-z:ℤ):ℝ)=((y-z:ℤ):ℝ) := by push_cast; ring
  rw [he] at hh
  have hdist : |((intervalPoint right z i-z:ℤ):ℝ)|≤(L:ℝ) := by
    have hL : (i:ℝ)+1≤L := by exact_mod_cast (show i+1≤L by omega)
    cases right
    · simp only [intervalPoint,Bool.false_eq_true,if_false,show z-(i:ℤ)-z= -(i:ℤ) by omega,
        Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ (i:ℝ) by positivity)]
      linarith only [hL]
    · rw [show intervalPoint true z i-z=(i:ℤ)+1 by simp [intervalPoint]; omega]
      push_cast
      rwa [abs_of_nonneg (by positivity)]
  linarith only [hh,hy,hdist]

theorem truncatedLinePeak_mean (F : Ω→ℤ→ℝ) (hmeas : ∀ x, Measurable (fun ω => F ω x))
    {B C c : ℝ} (hB : 0<B) (hC : 0<C) (hc : 0<c)
    (hbound : ∀ᵐ ω ∂μ, ∀ x, |F ω x|≤B) (right : Bool)
    (htail : ∀ z : ℤ, ∀ n : ℕ, μ.real {ω | 0<lineExcessSum right (F ω) n z}≤C*Real.exp (-c*n)) :
    ∃ K : ℝ, 0≤K ∧ ∀ L z, (∫ ω, truncatedLinePeak right (F ω) L z ∂μ)≤K := by
  classical
  let p := fun n : ℕ => B*(n:ℝ)*C*Real.exp (-c*n)
  have hp : Summable p := by
    have hh := (Real.summable_pow_mul_exp_neg_nat_mul 1 hc).mul_left (B*C)
    apply hh.congr
    intro n
    dsimp [p]
    ring
  have hpn : ∀ n, 0≤p n := fun n => by dsimp [p]; positivity
  refine ⟨∑' n, p n,tsum_nonneg hpn,?_⟩
  intro L z
  let E := fun n => {ω | 0<lineExcessSum right (F ω) n z}
  let H := fun (n : ℕ) => (E n).indicator (fun _ : Ω => B*(n:ℝ))
  have hS (n : ℕ) : Measurable (fun ω => lineExcessSum right (F ω) n z) := by
    simp_rw [lineExcessSum_eq_sum]
    exact Finset.measurable_sum _ (fun i _ => hmeas _)
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (hS n)
  have hH (n : ℕ) : Integrable (H n) μ := (integrable_const _).indicator (hE n)
  have hY : Measurable (fun ω => truncatedLinePeak right (F ω) L z) :=
    measurable_finiteMax fun (n : Fin (L+1)) => hS n.val
  have hYi : Integrable (fun ω => truncatedLinePeak right (F ω) L z) μ := by
    apply (integrable_const (B*(L:ℝ))).mono' hY.aestronglyMeasurable
    filter_upwards [hbound] with ω hw
    obtain ⟨hl,hu⟩ := truncatedLinePeak_bound right (F ω) hB.le hw L z
    rwa [Real.norm_of_nonneg hl]
  have hYH : ∀ᵐ ω ∂μ, truncatedLinePeak right (F ω) L z≤∑ n∈Finset.range (L+1), H n ω := by
    filter_upwards [hbound] with ω hw
    let n := argmax fun n : Fin (L+1) => lineExcessSum right (F ω) n.val z
    have hn : n.val∈Finset.range (L+1) := Finset.mem_range.mpr n.isLt
    have hnon (i : ℕ) : 0≤H i ω := by by_cases hi : ω∈E i <;> simp [H,hi]; positivity
    have hh := Finset.single_le_sum (f:=fun i => H i ω) (fun i _ => hnon i) hn
    change lineExcessSum right (F ω) n.val z≤_
    by_cases hpos : 0<lineExcessSum right (F ω) n.val z
    · have hn' : ω∈E n.val := hpos
      rw [show H n.val ω=B*(n.val:ℝ) by simp [H,hn']] at hh
      exact (le_abs_self _).trans ((lineExcessSum_bound right (F ω) hB.le hw _ _).trans hh)
    · exact (le_of_not_gt hpos).trans (Finset.sum_nonneg fun i _ => hnon i)
  have hHintegral (n : ℕ) : (∫ ω, H n ω ∂μ)≤p n := by
    unfold H
    rw [integral_indicator (hE n),setIntegral_const]
    change μ.real (E n) * (B*(n:ℝ))≤_
    have hh := mul_le_mul_of_nonneg_right (htail z n) (show 0≤B*(n:ℝ) by positivity)
    dsimp [p,E] at *
    linarith only [hh]
  calc
    _ ≤ ∫ ω, ∑ n∈Finset.range (L+1), H n ω ∂μ :=
      integral_mono_ae hYi (integrable_finsetSum _ fun n _ => hH n) hYH
    _ = ∑ n∈Finset.range (L+1), ∫ ω, H n ω ∂μ := integral_finsetSum _ fun n _ => hH n
    _ ≤ ∑ n∈Finset.range (L+1), p n := Finset.sum_le_sum fun n _ => hHintegral n
    _ ≤ _ := hp.sum_le_tsum _ (fun n _ => hpn n)

theorem lineExcessPeaks_finite (F : Ω→ℤ→ℝ) {C c : ℝ} (_hC : 0<C) (hc : 0<c) (right : Bool)
    (htail : ∀ z : ℤ, ∀ n : ℕ, μ.real {ω | 0<lineExcessSum right (F ω) n z}≤C*Real.exp (-c*n)) :
    ∀ᵐ ω ∂μ, ∀ z : ℤ, BddAbove (Set.range fun n => lineExcessSum right (F ω) n z) := by
  have hs : Summable (fun n : ℕ => C*Real.exp (-c*n)) := by
    have hh := (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left C
    simpa only [pow_zero,one_mul] using hh
  apply ae_all_iff.mpr
  intro z
  let E := fun n : ℕ => {ω | 0<lineExcessSum right (F ω) n z}
  have hsum : Summable (fun n => μ.real (E n)) :=
    hs.of_nonneg_of_le (fun _ => measureReal_nonneg) (htail z)
  have hf : (∑' n, μ (E n))≠∞ := by
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
  filter_upwards [ae_eventually_notMem hf] with ω hw
  obtain ⟨L,hL⟩ := eventually_atTop.mp hw
  exact (truncatedLinePeak_exact right (F ω) L z (fun n hn => le_of_not_gt (hL n hn.le))).1

theorem lineExcessPeak_truncation_tail (F : Ω→ℤ→ℝ) {C c : ℝ} (hC : 0<C) (hc : 0<c)
    (right : Bool) (htail : ∀ z : ℤ, ∀ n : ℕ,
      μ.real {ω | 0<lineExcessSum right (F ω) n z}≤C*Real.exp (-c*n))
    (L : ℕ) (z : ℤ) :
    μ.real {ω | lineExcessPeak right (F ω) z≠truncatedLinePeak right (F ω) L z}≤
      C/(1-Real.exp (-c))*Real.exp (-c*L) := by
  let E := fun j : ℕ => {ω | 0<lineExcessSum right (F ω) (L+1+j) z}
  have hs : {ω | lineExcessPeak right (F ω) z≠truncatedLinePeak right (F ω) L z}⊆⋃ j,E j := by
    intro ω hw
    by_contra! hnone
    apply hw
    apply (truncatedLinePeak_exact right (F ω) L z ?_).2
    intro n hn
    have he : L+1+(n-(L+1))=n := by omega
    exact le_of_not_gt (by intro h; exact hnone (mem_iUnion.mpr ⟨n-(L+1),by simpa only [E,mem_setOf_eq,he] using h⟩))
  let b := fun j : ℕ => C*Real.exp (-c*(L:ℝ))*Real.exp (-c*j)
  have hb : Summable b := by
    have hh := (Real.summable_pow_mul_exp_neg_nat_mul 0 hc).mul_left (C*Real.exp (-c*(L:ℝ)))
    simpa only [pow_zero,one_mul] using hh
  have hbn : ∀ j, 0≤b j := fun j => by dsimp [b]; positivity
  have hprob (j : ℕ) : μ (E j)≤ENNReal.ofReal (b j) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E j))]
    apply ENNReal.ofReal_le_ofReal
    apply (htail z (L+1+j)).trans
    dsimp [b]
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC.le
    push_cast
    linarith only [hc]
  have hmass := (measure_mono hs).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum hprob))
  rw [← ENNReal.ofReal_tsum_of_nonneg hbn hb] at hmass
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (tsum_nonneg hbn)] at hh
  apply hh.trans_eq
  have he (j : ℕ) : Real.exp (-c*j)=(Real.exp (-c))^j := by rw [← Real.exp_nat_mul,mul_comm (-c)]
  simp_rw [b,he,tsum_mul_left]
  rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))]
  ring

end
end FiniteRange.Games
