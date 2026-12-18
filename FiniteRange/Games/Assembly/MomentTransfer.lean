import FiniteRange.Games.Assembly.LevelConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! G1/H10. Bounded fixed-parameter evaluations converging almost
surely also converge in every positive finite absolute moment. -/
open Filter Topology MeasureTheory Real
namespace FiniteRange.Games
noncomputable section
variable {Ω T : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem bounded_moment_convergence {F : Filter T} [F.IsCountablyGenerated]
    (f : T→Ω→ℝ) (v : ℝ) {B a : ℝ} (_hB : 0≤B) (ha : 0<a)
    (hmes : ∀ᶠ t in F, AEMeasurable (f t) μ)
    (hbound : ∀ᶠ t in F, ∀ᵐ ω ∂μ, |f t ω|≤B)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun t => f t ω) F (𝓝 v)) :
    Tendsto (fun t => ∫ ω, |f t ω-v|^a ∂μ) F (𝓝 0) := by
  let φ := fun x : ℝ => |x-v|^a
  have hφ : Continuous φ := (continuous_rpow_const ha.le).comp
    (continuous_abs.comp (continuous_id.sub continuous_const))
  have hφv : φ v=0 := by simp [φ,zero_rpow ha.ne']
  have hmeas : ∀ᶠ t in F, AEStronglyMeasurable (fun ω => φ (f t ω)) μ := by
    filter_upwards [hmes] with t ht
    exact (hφ.measurable.comp_aemeasurable ht).aestronglyMeasurable
  have hbd : ∀ᶠ t in F, ∀ᵐ ω ∂μ, ‖φ (f t ω)‖≤(B+|v|)^a := by
    filter_upwards [hbound] with t ht
    filter_upwards [ht] with ω hw
    dsimp [φ]
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left hw _)) ha.le
  have hlim' : ∀ᵐ ω ∂μ, Tendsto (fun t => φ (f t ω)) F (𝓝 (0:ℝ)) := by
    filter_upwards [hlim] with ω hω
    rw [← hφv]
    exact (hφ.continuousAt.tendsto.comp hω)
  have hh := tendsto_integral_filter_of_dominated_convergence
    (f:=fun _ : Ω => (0:ℝ)) (fun _ => (B+|v|)^a) hmeas hbd
    (integrable_const _) hlim'
  simpa only [integral_zero,φ] using hh

namespace TranslateModel
variable {X I J E : Type*} [AddCommGroup X] [MetricSpace X]
    {d : ℕ} (m : TranslateModel X I J μ d)
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [IsProbabilityMeasure μ] in
theorem tilted_discount_aemeasurable (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    (p : E) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    {rate : ℝ} (hr : 0<rate) (hr' : rate≤1) (x : X) :
    AEMeasurable (fun ω => (m.tiltedGame pos ω p).discountValue m.rule rate x) μ := by
  let g' := fun ω => (m.tiltedGame pos ω p).reward
  have hg' : Measurable g' := by
    apply measurable_pi_iff.mpr
    intro x
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have hh := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply x).comp m.measurable))
    change Measurable (fun ω => (m.tiltedGame pos ω p).reward x i j)
    simpa only [Function.comp_apply,tiltedGame,game,latticeGame_tilt_reward] using
      hh.sub_const (projectedPotential pos p (m.moves i j))
  have hb : ∀ᵐ ω ∂μ, ∀ x i j, |g' ω x i j|≤M+m.D*‖p‖ := by
    filter_upwards [hpay] with ω hw
    exact m.projected_payoff pos hdist p hw
  exact aemeasurable_discountValue (fun x i j => x+m.moves i j) g' μ hg' m.rule hr hr'
    (add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg _))) hb x

theorem coincident_moments (pos : X→+E) (hdist : ∀ x y, dist x y=‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j|≤M)
    (p : E) (heq : m.floorLevel pos r p=m.level pos r p) (x : X) {a : ℝ} (ha : 0<a) :
    Tendsto (fun n : ℕ => ∫ ω, |m.mean (projectedPotential pos p) n x ω-m.level pos r p|^a ∂μ)
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => ∫ ω, |(m.tiltedGame pos ω p).discountValue m.rule (1/t) x-m.level pos r p|^a ∂μ)
      atTop (𝓝 0) := by
  let Q : Set E := {p}
  let p' : Q := ⟨p,Set.mem_singleton p⟩
  have heq' : ∀ q∈Q, m.floorLevel pos r q=m.level pos r q := by
    intro q hq
    have hqp : q=p := hq
    rwa [hqp]
  have hc := (m.coincident_compact_limits pos hdist hM hpay (Q:=Q) isCompact_singleton heq').2.2
  have hhor : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => m.mean (projectedPotential pos p) n x ω)
      atTop (𝓝 (m.level pos r p)) := by
    filter_upwards [hc] with ω hw
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hw.1 1 zero_le_one (ε/2) (half_pos he),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (dist x 0))]
      with n hn hx
    rw [Real.dist_eq]
    exact (hn p' x (by simpa only [one_mul] using hx)).trans_lt (half_lt_self he)
  have hdisc : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => (m.tiltedGame pos ω p).discountValue m.rule (1/t) x)
      atTop (𝓝 (m.level pos r p)) := by
    filter_upwards [hc] with ω hw
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hw.2 1 zero_le_one (ε/2) (half_pos he),eventually_ge_atTop (dist x 0)]
      with t ht hx
    rw [Real.dist_eq]
    exact (ht p' x (by simpa only [one_mul] using hx)).trans_lt (half_lt_self he)
  have hpay' : ∀ᵐ ω ∂μ, ∀ x i j, |(m.tiltedGame pos ω p).reward x i j|≤M+m.D*‖p‖ := by
    filter_upwards [hpay] with ω hw
    exact m.projected_payoff pos hdist p hw
  have hB : 0≤M+m.D*‖p‖ := add_nonneg hM (mul_nonneg m.pos.le (norm_nonneg _))
  constructor
  · apply bounded_moment_convergence _ _ hB ha _ _ hhor
    · exact Eventually.of_forall fun n => (m.mean_measurable m.g m.measurable (projectedPotential pos p) n x).aemeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      filter_upwards [hpay'] with ω hw
      exact (m.tiltedGame pos ω p).average_bound m.rule hw hn x
  · apply bounded_moment_convergence _ _ hB ha _ _ hdisc
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact m.tilted_discount_aemeasurable pos hdist p hM hpay
        (by positivity) ((one_div_le_one_div_of_le zero_lt_one ht).trans_eq (by norm_num)) x
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      filter_upwards [hpay'] with ω hw
      exact (m.tiltedGame pos ω p).discountValue_bound m.rule
        (by positivity) ((one_div_le_one_div_of_le zero_lt_one ht).trans_eq (by norm_num)) hB hw x

end TranslateModel
end
end FiniteRange.Games
