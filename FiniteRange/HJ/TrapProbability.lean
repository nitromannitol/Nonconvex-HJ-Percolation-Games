import FiniteRange.HJ.TrapPoisson
import FiniteRange.HJ.TrapScales
import FiniteRange.Shared.Grid
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Metric Filter
open scoped ENNReal Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The finite cover supplied by the Euclidean grid. -/
def TrapCover (d : ℕ) (m : ℕ) (s : Finset (Space d)) : Prop :=
  (s.card : ℝ) ≤ ((4*(d+1 : ℝ)+1)*((m:ℝ)*trapScale m))^d ∧
    ∀ x : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m →
      ∃ y ∈ s, dist x y ≤ trapDistance m/2

theorem trapCover_exists (d m : ℕ) (hm : 2 ≤ m) :
    ∃ s : Finset (Space d), TrapCover d m s := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hR : 0 < trapScale m := trapScale_pos m
  have hD : 0 < trapDistance m := by unfold trapDistance; positivity
  have hT : 0 ≤ (m:ℝ)*trapTime m := by unfold trapTime; positivity
  have hdim : 0 < (d+1:ℝ) := by positivity
  obtain ⟨s,_,hcard,hcover⟩ := FiniteRange.Shared.euclidean_grid
    {x : Space d | ‖x‖ ≤ (m:ℝ)*trapTime m} hT
    (show 0 < trapDistance m/(2*(d+1:ℝ)) by positivity) (fun _ hx => hx)
  refine ⟨s,⟨?_,?_⟩⟩
  · apply hcard.trans
    apply pow_le_pow_left₀ (by positivity)
    have he : 2*((m:ℝ)*trapTime m)/(trapDistance m/(2*(d+1:ℝ))) =
        4*(d+1:ℝ)*((m:ℝ)*trapScale m) := by
      unfold trapTime trapDistance
      field_simp
      ring
    rw [he]
    have hh : 1 ≤ (m:ℝ)*trapScale m := by nlinarith [trapScale_two_le m]
    nlinarith
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx
    refine ⟨y,hy,hxy.trans_eq ?_⟩
    field_simp

def trapBadEvent (ξ : Ω → TrapConfiguration d) (m : ℕ) (s : Finset (Space d)) : Set Ω :=
  if 2 ≤ m then
    (⋃ y ∈ s, {ω | ¬ (ξ ω m ∩ Metric.ball y (trapDistance m/2)).Nonempty}) ∪
      ⋃ k : ℕ, {ω | (ξ ω (m+1+k) ∩ Metric.ball 0 (2*(m:ℝ)*trapTime m+1)).Nonempty}
  else ∅

theorem trap_ball_volume_real (x : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) = r^d * volume.real (Metric.ball (0 : Space d) 1) := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume x hr,ENNReal.toReal_mul,
    finrank_euclideanSpace_fin,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

/-- Rapidly increasing radii give the geometric tail of the higher intensities. -/
theorem trapIntensity_succ_le_half {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    trapIntensity d (m+1) ≤ trapIntensity d m / 2 := by
  have hR := trapScale_two_le m
  have hRpos := trapScale_pos m
  have hpow : 2*trapScale m ≤ trapScale (m+1) := by
    rw [trapScale_succ]
    calc
      _ ≤ trapScale m * trapScale m := mul_le_mul_of_nonneg_right hR hRpos.le
      _ ≤ trapScale m^4 := by
        rw [← pow_two]
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have htwo : (2:ℝ) ≤ 2^d := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  have hbase : 2*trapScale m^d ≤ trapScale (m+1)^d := by
    calc
      _ ≤ (2:ℝ)^d*trapScale m^d := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ = (2*trapScale m)^d := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hpow _
  unfold trapIntensity
  have hh := (inv_le_inv₀ (pow_pos (trapScale_pos (m+1)) d)
    (mul_pos (by norm_num : (0:ℝ) < 2) (pow_pos hRpos d))).mpr hbase
  calc
    _ ≤ (2*trapScale m^d)⁻¹ := hh
    _ = _ := by field_simp

theorem trapIntensity_tail {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑' k : ℕ, trapIntensity d (m+1+k) ≤ 2*trapIntensity d (m+1) := by
  have hgeom : ∀ k : ℕ, trapIntensity d (m+1+k) ≤
      trapIntensity d (m+1)*(1/2:ℝ)^k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show m+1+(k+1)=m+1+k+1 by omega,pow_succ,← mul_assoc]
      exact (trapIntensity_succ_le_half hd _).trans (by linarith)
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs' := hs.mul_left (trapIntensity d (m+1))
  have hn : Summable (fun k : ℕ => trapIntensity d (m+1+k)) :=
    Summable.of_nonneg_of_le (fun _ => trapIntensity_nonneg _ _) hgeom hs'
  calc
    _ ≤ ∑' k : ℕ, trapIntensity d (m+1)*(1/2:ℝ)^k := hn.tsum_le_tsum hgeom hs'
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

omit [MeasurableSpace Ω] in
/-- A good event gives the exact uniform local trap hypotheses from H2. -/
theorem trap_good_geometry {ξ : Ω → TrapConfiguration d} {m : ℕ} {s : Finset (Space d)}
    (hm : 2 ≤ m) (hcover : TrapCover d m s) {ω : Ω} (hgood : ω ∉ trapBadEvent ξ m s) :
    ∀ x : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m →
      ∃ z ∈ ξ ω m, ‖x-z‖ ≤ trapDistance m ∧
        ∀ j > m, ∀ w ∈ ξ ω j, (m:ℝ)*trapTime m+1 ≤ ‖w-x‖ := by
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hcover.2 x hx
  rw [trapBadEvent,if_pos hm] at hgood
  have hn : (ξ ω m ∩ Metric.ball y (trapDistance m/2)).Nonempty := by
    by_contra h
    exact hgood (Or.inl (mem_iUnion₂.mpr ⟨y,hy,h⟩))
  obtain ⟨z,hz,hzy⟩ := hn
  refine ⟨z,hz,?_,?_⟩
  · have h := dist_triangle x y z
    rw [dist_eq_norm x z,dist_comm y z] at h
    exact h.trans (by linarith [mem_ball.mp hzy])
  · intro j hj w hw
    have hfar : 2*(m:ℝ)*trapTime m+1 ≤ ‖w‖ := by
      by_contra! hh
      let k := j-(m+1)
      have he : m+1+k=j := by dsimp [k]; omega
      apply hgood
      refine Or.inr (mem_iUnion.mpr ⟨k,?_⟩)
      rw [he]
      exact ⟨w,hw,by simpa [Metric.mem_ball,dist_eq_norm] using hh⟩
    have h := norm_add_le (w-x) x
    rw [sub_add_cancel] at h
    linarith

set_option maxHeartbeats 1000000 in
/-- The manuscript's summable exceptional probability. The geometric
cover is shared with the other finite-range estimates. -/
theorem trap_bad_probability {d : ℕ} (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d))
    (s : ℕ → Finset (Space d)) (hcover : ∀ m ≥ 2, TrapCover d m (s m)) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ m,
      μ (trapBadEvent Q.points m (s m)) ≤ ENNReal.ofReal
        (C*((m:ℝ)*trapScale m)^d*Real.exp (-a*trapScale m^d)+
          C*(m:ℝ)^d/trapScale m^d) := by
  let V := volume.real (Metric.ball (0 : Space d) 1)
  have hV : 0 < V := by
    apply ENNReal.toReal_pos
    · exact measure_ball_pos volume _ zero_lt_one |>.ne'
    · exact measure_ball_lt_top.ne
  let a := V/(2:ℝ)^d
  let C := max ((4*(d+1:ℝ)+1)^d) (2*V*3^d)
  have ha : 0 < a := by dsimp [a]; positivity
  have hC : 0 ≤ C := (by positivity : 0 ≤ (4*(d+1:ℝ)+1)^d).trans (le_max_left _ _)
  refine ⟨a,C,ha,hC,?_⟩
  intro m
  by_cases hm : 2 ≤ m
  · have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hR := trapScale_pos m
    have hTpos : 0 < (m:ℝ)*trapTime m := by unfold trapTime; positivity
    have hDpos : 0 < trapDistance m/2 := by unfold trapDistance; positivity
    have hballpos : 0 < 2*(m:ℝ)*trapTime m+1 := by linarith
    have hsingle : ∀ y : Space d,
        μ {ω | ¬ (Q.points ω m ∩ Metric.ball y (trapDistance m/2)).Nonempty} =
          ENNReal.ofReal (Real.exp (-a*trapScale m^d)) := by
      intro y
      rw [poisson_void Q hm measurableSet_ball measure_ball_lt_top,
        trap_ball_volume_real y hDpos]
      congr 2
      dsimp [trapIntensity,trapDistance,a,V]
      rw [div_pow,← pow_mul,Nat.mul_comm 2 d,pow_mul]
      field_simp
    have hfinite : μ (⋃ y ∈ s m,
        {ω | ¬ (Q.points ω m ∩ Metric.ball y (trapDistance m/2)).Nonempty}) ≤
        ENNReal.ofReal (C*((m:ℝ)*trapScale m)^d*Real.exp (-a*trapScale m^d)) := by
      refine (measure_biUnion_finset_le (s m) _).trans ?_
      simp only [hsingle,Finset.sum_const,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply (hcover m hm).1.trans
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hlarge : volume.real (Metric.ball (0 : Space d) (2*(m:ℝ)*trapTime m+1)) ≤
        V*(3*(m:ℝ)*trapTime m)^d := by
      rw [trap_ball_volume_real _ hballpos,mul_comm]
      apply mul_le_mul_of_nonneg_left _ hV.le
      apply pow_le_pow_left₀ hballpos.le
      have ht : 1 ≤ (m:ℝ)*trapTime m := by
        unfold trapTime
        nlinarith [trapScale_two_le m,pow_le_pow_right₀ (show 1 ≤ trapScale m by linarith [trapScale_two_le m])
          (show 1 ≤ 3 by norm_num)]
      linarith
    have hhigh : μ (⋃ k : ℕ,
        {ω | (Q.points ω (m+1+k) ∩ Metric.ball 0 (2*(m:ℝ)*trapTime m+1)).Nonempty}) ≤
        ENNReal.ofReal (C*(m:ℝ)^d/trapScale m^d) := by
      let B := volume.real (Metric.ball (0 : Space d) (2*(m:ℝ)*trapTime m+1))
      let A : ℕ → Set Ω := fun k =>
        {ω | (Q.points ω (m+1+k) ∩ Metric.ball 0 (2*(m:ℝ)*trapTime m+1)).Nonempty}
      have hpr : ∀ k : ℕ, μ (A k) ≤ ENNReal.ofReal (trapIntensity d (m+1+k)*B) :=
        fun k => poisson_hit_bound Q (by omega) (trapIntensity_nonneg _ _) measurableSet_ball measure_ball_lt_top
      have hs₀ : Summable (fun k : ℕ => trapIntensity d (k+(m+1))) :=
        (summable_nat_add_iff (m+1)).mpr (trapIntensity_summable hd)
      have hs : Summable (fun k : ℕ => trapIntensity d (m+1+k)*B) := by
        simpa only [add_comm (m+1)] using hs₀.mul_right B
      refine (measure_iUnion_le A).trans ((ENNReal.tsum_le_tsum hpr).trans ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (trapIntensity_nonneg _ _) measureReal_nonneg) hs,
        tsum_mul_right]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (2*trapIntensity d (m+1))*B :=
          mul_le_mul_of_nonneg_right (trapIntensity_tail hd m) measureReal_nonneg
        _ ≤ (2*trapIntensity d (m+1))*(V*(3*(m:ℝ)*trapTime m)^d) :=
          mul_le_mul_of_nonneg_left hlarge (mul_nonneg (by norm_num) (trapIntensity_nonneg d (m+1)))
        _ = (2*V*3^d)*(m:ℝ)^d/trapScale m^d := by
          rw [trapIntensity,trapScale_succ,trapTime]
          rw [mul_pow,mul_pow,pow_right_comm (trapScale m) 3 d,pow_right_comm (trapScale m) 4 d]
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
    rw [trapBadEvent,if_pos hm]
    exact (measure_union_le _ _).trans ((add_le_add hfinite hhigh).trans
      (by rw [ENNReal.ofReal_add (by positivity) (by positivity)]))
  · rw [trapBadEvent,if_neg hm,measure_empty]
    exact zero_le

end FiniteRange.HJ
