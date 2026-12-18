import FiniteRange.Games.SpatialTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! C7: quantitative spatial nonuniformity. The width saving X13 yields
sublinear separation, and a finite line of separated centers gives
independent trials with exponentially small joint failure. -/

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FiniteRange.Games.Counterexample

noncomputable section

theorem transverse_nsmul (k : ℕ) (z : PlaneSite) :
    transverse (k • z) = (k:ℤ)*transverse z := by
  induction k with
  | zero => simp [transverse]
  | succ k ih => rw [succ_nsmul,transverse_add,ih,Nat.cast_add,Nat.cast_one]; ring

theorem width_ratio_zero (w : ℕ → ℕ) (hX13 : X13SublinearWidth w)
    (hw : Tendsto w atTop atTop) : Tendsto (fun m => (roundedWidth (w m):ℝ)/m) atTop (𝓝 0) := by
  obtain ⟨c,ε,hc,hε,hpow⟩ := hX13
  have he : Tendsto (fun m : ℕ => (m:ℝ)^(-ε)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun m : ℕ => (2/c)*(m:ℝ)^(-ε)) atTop (𝓝 0) := by
    simpa using he.const_mul (2/c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun m => by positivity)
  · filter_upwards [hpow,hw.eventually (eventually_ge_atTop 4),eventually_gt_atTop 0] with m hm hwm hm0
    have hround : roundedWidth (w m) ≤ 2*w m := by unfold roundedWidth; omega
    have hround' : (roundedWidth (w m):ℝ) ≤ 2*(w m:ℝ) := by exact_mod_cast hround
    have hm' : (0:ℝ)<m := by exact_mod_cast hm0
    have h' : (w m:ℝ) ≤ (m:ℝ)^(1-ε)/c := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using hm)
    calc
      _ ≤ 2*((m:ℝ)^(1-ε)/c)/(m:ℝ) :=
        div_le_div_of_nonneg_right (hround'.trans (mul_le_mul_of_nonneg_left h' (by norm_num))) hm'.le
      _ = (2/c)*((m:ℝ)^((1-ε)-1)) := by
        rw [Real.rpow_sub hm' (1-ε) 1,Real.rpow_one]
        ring
      _ = _ := by congr 2; ring

/-- Uniform positive probability of a quarter gap between the origin and
the start in any specified direction with nonzero transverse component. -/
theorem spatial_gap_positive (p : unitInterval) (w : ℕ → ℕ)
    (hX10 : X10CriticalRectangles p w) (hX12 : X12CrossingUpper p w)
    (f : PlaneSite) (hf : transverse f ≠ 0) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, Even (m:ℤ) →
      c ≤ (bondLaw PlaneSite p).real {ω | ∀ rule,
        (1:ℝ)/4 ≤ (game upward ω).average rule (12*m) 0 -
          (game upward ω).average rule (12*m) ((6*roundedWidth (w m)) • f)} := by
  obtain ⟨c,hc,hLong⟩ := longTest_positive_probability p w hX10 (L := 12) (by norm_num)
  obtain ⟨c',hc',hShort⟩ := shortTest_positive_probability p w hX10 hX12 (L := 12) (by norm_num)
  refine ⟨c*c',mul_pos hc hc',?_⟩
  filter_upwards [hLong,hShort,hX10.width_tendsto.eventually (eventually_ge_atTop 16),
    eventually_gt_atTop 0] with m hL hS hw hm he
  let a : ℤ := stripOffset (w m)
  let W : ℤ := roundedWidth (w m)
  have ha : 1 < a := by dsimp [a,stripOffset]; omega
  have hW : 0 < W := by dsimp [W,roundedWidth]; omega
  have haw : a ≤ W := by dsimp [a,W,stripOffset,roundedWidth]; omega
  let y := (6*roundedWidth (w m)) • f
  have ht : 1 ≤ |transverse f| := by
    rcases lt_or_gt_of_ne hf with h|h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  have hsep : 2*(a+W) < |transverse 0-transverse y| := by
    dsimp [y]
    rw [transverse_nsmul,show transverse (0:PlaneSite)=0 by rfl,zero_sub,abs_neg,abs_mul]
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (6:ℤ)*(roundedWidth (w m):ℤ))]
    change 2*(a+W) < 6*W*|transverse f|
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*W)]
  have hgap := two_start_gap p (m := (m:ℤ)) ha hW.le (by exact_mod_cast hm) 0 y hsep
  have hprod := mul_le_mul (hL he) (hS he) hc'.le (by positivity :
    0 ≤ (bondLaw PlaneSite p).real {ω | LongTest ω a W (m:ℤ) 12})
  have hnat : (12*(m:ℤ)).toNat = 12*m := by omega
  rw [hnat] at hgap
  exact hprod.trans hgap

/-- The joint probability that every translated trial fails is exactly
the product of the single-trial failure probabilities when the determining
supports are disjoint. -/
theorem shifted_trials_failure (p : unitInterval) (S : Finset (PlaneSite×Bool))
    (E : Set (BondField PlaneSite)) (hE : ReadsOnly E S)
    {k : ℕ} (center : Fin k → PlaneSite)
    (hd : Pairwise fun i j => Disjoint (shiftedSupport (center i) S) (shiftedSupport (center j) S)) :
    (bondLaw PlaneSite p).real {ω | ∀ i, shiftBond (center i) ω ∉ E} =
      (1-(bondLaw PlaneSite p).real E)^k := by
  let F (i : Fin k) := shiftBond (center i) ⁻¹' Eᶜ
  have hread (i : Fin k) : ReadsOnly (F i) (shiftedSupport (center i) S) := by
    apply shiftedTest_readsOnly
    intro ω ω' h
    exact not_congr (hE ω ω' h)
  have hi := independent_disjoint_tests p _ F hread hd
  have hinter := hi.meas_biInter Finset.univ
  simp only [Finset.mem_univ,Set.iInter_true] at hinter
  have hset : {ω | ∀ i, shiftBond (center i) ω ∉ E} = ⋂ i, F i := by
    ext ω
    simp [F]
  rw [hset,measureReal_def,hinter,ENNReal.toReal_prod]
  have heq (i : Fin k) : (bondLaw PlaneSite p).real (F i) =
      1-(bondLaw PlaneSite p).real E := by
    rw [show F i = shiftBond (center i) ⁻¹' Eᶜ by rfl,
      shiftedTest_probability p _ (finiteSupport_measurable S hE).compl,
      measureReal_compl (finiteSupport_measurable S hE),probReal_univ]
  simp_rw [← measureReal_def,heq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- A uniform lower bound c on success probabilities gives the geometric
failure estimate for all the trials in a row. -/
theorem shifted_trials_failure_le (p : unitInterval) (S : Finset (PlaneSite×Bool))
    (E : Set (BondField PlaneSite)) (hE : ReadsOnly E S)
    {k : ℕ} (center : Fin k → PlaneSite)
    (hd : Pairwise fun i j => Disjoint (shiftedSupport (center i) S) (shiftedSupport (center j) S))
    {c : ℝ} (_hc : 0 ≤ c) (hprob : c ≤ (bondLaw PlaneSite p).real E) :
    (bondLaw PlaneSite p).real {ω | ∀ i, shiftBond (center i) ω ∉ E} ≤ Real.exp (-c*k) := by
  rw [shifted_trials_failure p S E hE center hd]
  have hp : (bondLaw PlaneSite p).real E ≤ 1 := by
    simpa only [probReal_univ] using
      (measureReal_mono (μ := bondLaw PlaneSite p) (Set.subset_univ E) (measure_ne_top _ _))
  calc
    _ ≤ (1-c)^k := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ (Real.exp (-c))^k := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end
end FiniteRange.Games.Counterexample
