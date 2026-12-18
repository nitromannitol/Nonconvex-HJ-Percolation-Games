import FiniteRange.Games.CoupledLimits
import FiniteRange.Games.Assembly.ExponentialConclusion
import FiniteRange.Games.Assembly.MomentTransfer

/-! O5. The same deterministic entry error bounds both normalized
evaluations uniformly over starts and slopes. A countable coupling
transfers the common compact event and absolute moment convergence. -/

open MeasureTheory Filter Topology Set FiniteRange.Shared

namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section

variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  (q : I→J→Site d) (g : Ω→PayoffField (Site d) I J)
  (G : ℕ→Ω→PayoffField (Site d) I J) (rule : Rule)
  {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hm : ∀ i j, ‖embed (q i j)‖≤D)
  (δ : ℕ→ℝ) (hδ : ∀ j, 0≤δ j)
  (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
  (herror : ∀ j, ∀ᵐ ω ∂μ, ∀ x i k, |g ω x i k-G j ω x i k|≤δ j)

omit [IsProbabilityMeasure μ] in
include hM hD hm hδ hpay herror in
theorem coupled_translate_errors (j : ℕ) :
    ∀ᵐ ω ∂μ, ∀ (origin : Site d) (p : moveSpan q) (x : moveGroup q),
      (∀ n : ℕ, 0<n →
        |(translateGame q origin g ω p).average rule n x-
          (translateGame q origin (G j) ω p).average rule n x|≤δ j) ∧
      (∀ rate : ℝ, 0<rate → rate≤1 →
        |(translateGame q origin g ω p).discountValue rule rate x-
          (translateGame q origin (G j) ω p).discountValue rule rate x|≤δ j) := by
  filter_upwards [hpay,herror j] with ω hp he origin p x
  have hpay' (x : Site d) (i : I) (k : J) : |G j ω x i k|≤M+δ j := by
    have hh := abs_add_le (G j ω x i k-g ω x i k) (g ω x i k)
    rw [sub_add_cancel,abs_sub_comm (G j ω x i k)] at hh
    exact hh.trans (by linarith only [hp x i k,he x i k])
  have hB : 0≤M+D*‖p.val‖ := by positivity
  have hB' : 0≤M+δ j+D*‖p.val‖ := add_nonneg (add_nonneg hM (hδ j)) (mul_nonneg hD (norm_nonneg _))
  constructor
  · intro n hn
    rw [translateGame_average,translateGame_average]
    exact sampleGame_coupling_average q g (G j) ω p.val rule he hn (origin+x.val)
  · intro rate hr hr'
    rw [translateGame_discountValue,translateGame_discountValue]
    exact sampleGame_coupling_discount q g (G j) ω p.val rule hB hB' (hδ j)
      (sampleGame_bound q g ω p.val hp hm) (sampleGame_bound q (G j) ω p.val hpay' hm)
      he hr hr' (origin+x.val)

include hM hD hm hpay in
theorem coupled_game_moments (hg : Measurable g) (h : moveSpan q→ℝ)
    (hconv : ∀ᵐ ω ∂μ, StartLimits q g rule h ω) :
    ∀ (x : Site d) (p : moveSpan q) (a : ℝ), 1≤a →
      Tendsto (fun n => ∫ ω, |(sampleGame q g ω p.val).average rule n x-h p|^a ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun l => ∫ ω, |(sampleGame q g ω p.val).discountValue rule l x-h p|^a ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
  intro x p a ha
  let B := M+D*‖p.val‖
  have hB : 0≤B := by dsimp [B]; positivity
  let f := fun ω => (sampleGame q g ω p.val).reward
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro y
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    have hh := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_pi_apply y).comp hg))
    exact hh.sub_const (linearPotential p.val (q i j))
  have hb : ∀ᵐ ω ∂μ, ∀ y i j, |f ω y i j|≤B :=
    hpay.mono fun ω hw => sampleGame_bound q g ω p.val hw hm
  constructor
  · apply bounded_moment_convergence _ _ hB (zero_lt_one.trans_le ha)
    · exact Eventually.of_forall fun n =>
        ((measurable_evaluation (fun y i j => y+q i j) f hf rule 1 1 n x).div_const _).aemeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact hb.mono fun ω hw => (sampleGame q g ω p.val).average_bound rule hw hn x
    · exact hconv.mono fun ω hw => (hw x p).1
  · apply bounded_moment_convergence _ _ hB (zero_lt_one.trans_le ha)
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with l hl hl'
      exact aemeasurable_discountValue (fun y i j => y+q i j) f μ hf rule hl hl'.le hB hb x
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with l hl hl'
      exact hb.mono fun ω hw => (sampleGame q g ω p.val).discountValue_bound rule hl hl'.le hB hw x
    · exact hconv.mono fun ω hw => (hw x p).2

include hM hD hm hδ hpay herror in
theorem coupled_game_convergence (hg : Measurable g)
    (hδlim : Tendsto δ atTop (𝓝 0)) (v : ℕ→moveSpan q→ℝ)
    (hc : ∀ j, GameConvergence μ q (G j) rule (v j) D) :
    ∃ h : moveSpan q→ℝ,
      (∀ j p, |v j p-h p|≤δ j) ∧ GameConvergence μ q g rule h D := by
  have hp (p : moveSpan q) := coupled_limit_transfer (μ:=μ) (atTop : Filter ℕ)
    (fun ω n => (sampleGame q g ω p.val).average rule n 0)
    (fun j ω n => (sampleGame q (G j) ω p.val).average rule n 0)
    (fun j => v j p) δ hδ hδlim
    (fun j => (herror j).mono fun ω he => (eventually_gt_atTop 0).mono fun n hn =>
      sampleGame_coupling_average q g (G j) ω p.val rule he hn 0)
    (fun j => ((hc j).2.1).mono fun ω hw => (hw.2 0 p).1)
  choose h hh hv hfixed using hp
  refine ⟨h, fun j p=>hv p j,?_⟩
  have hlip (p r : moveSpan q) : h p≤h r+D*dist p r :=
    le_of_tendsto_of_tendsto (hh p) ((hh r).add_const (D*dist p r))
      (Eventually.of_forall fun j => (hc j).1 p r)
  have he : ∀ᵐ ω ∂μ, CompactEvent q g rule h ω := by
    filter_upwards [ae_all_iff.mpr (fun j => (hc j).2.1),
      ae_all_iff.mpr (coupled_translate_errors q g G rule hM hD hm δ hδ hpay herror)] with ω hω heω
    intro x Q hQ
    constructor
    · intro A hA ε hε
      obtain ⟨j,hj⟩ := ((tendsto_order.mp hδlim).2 (ε/4) (by positivity)).exists
      filter_upwards [((hω j).1 x Q hQ).1 A hA (ε/2) (half_pos hε),eventually_gt_atTop 0]
        with n hn hn' p y hy
      have h₁ := (heω j x p.val y).1 n hn'
      have h₂ := hn p y hy
      have h₃ := hv p.val j
      have ht := abs_add_le ((translateGame q x g ω p.val).average rule n y-
        (translateGame q x (G j) ω p.val).average rule n y)
        ((translateGame q x (G j) ω p.val).average rule n y-v j p.val+(v j p.val-h p.val))
      have ht' := abs_add_le ((translateGame q x (G j) ω p.val).average rule n y-v j p.val) (v j p.val-h p.val)
      simp only [sub_add_sub_cancel] at ht ht'
      linarith only [h₁,h₂,h₃,ht,ht',hj]
    · intro A hA ε hε
      obtain ⟨j,hj⟩ := ((tendsto_order.mp hδlim).2 (ε/4) (by positivity)).exists
      filter_upwards [((hω j).1 x Q hQ).2 A hA (ε/2) (half_pos hε),eventually_ge_atTop (1:ℝ)]
        with t ht ht' p y hy
      have htp : 0<t := zero_lt_one.trans_le ht'
      have h₁ := (heω j x p.val y).2 (1/t) (by positivity : 0<1/t)
        ((div_le_iff₀ htp).mpr (by simpa using ht'))
      have h₂ := ht p y hy
      have h₃ := hv p.val j
      have hh := abs_add_le ((translateGame q x g ω p.val).discountValue rule (1/t) y-
        (translateGame q x (G j) ω p.val).discountValue rule (1/t) y)
        ((translateGame q x (G j) ω p.val).discountValue rule (1/t) y-v j p.val+(v j p.val-h p.val))
      have hh' := abs_add_le ((translateGame q x (G j) ω p.val).discountValue rule (1/t) y-v j p.val) (v j p.val-h p.val)
      simp only [sub_add_sub_cancel] at hh hh'
      linarith only [h₁,h₂,h₃,hh,hh',hj]
  have hes : ∀ᵐ ω ∂μ, StartLimits q g rule h ω := he.mono fun ω hw => CompactEvent.starts q g rule h hw
  refine ⟨hlip,he.and hes,?_⟩
  exact coupled_game_moments q g rule hM hD hm hpay hg h hes

end
end FiniteRange.Games
