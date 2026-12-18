import FiniteRange.HJ.TrapCounterexample
import FiniteRange.HJ.Assembly.SmoothKernel
import FiniteRange.HJ.Assembly.MarkedStationary
import FiniteRange.Shared.LipschitzApproximation

/-! Theorem 1.2. An example on a probability space in every positive dimension,
with simultaneous even and odd limits for arbitrary uniformly continuous data. -/
open MeasureTheory Filter Topology
namespace FiniteRange.HJ
variable {d : ℕ}

def FailsAtUnitTime (S : Evolution d) : Prop :=
  ¬ ∃ a : ℝ, Tendsto (fun ε => rescaledEvolution S ε 1 0 0) (𝓝[>] 0) (𝓝 a)

theorem unit_time_failure {S : Evolution d}
    (hl : liminf (fun t => affineDecrease S t 0 0) atTop = 0)
    (hu : limsup (fun t => affineDecrease S t 0 0) atTop = 1) : FailsAtUnitTime S := by
  rintro ⟨a,ha⟩
  have h : Tendsto (fun t => affineDecrease S t 0 0) atTop (𝓝 (-a)) := by
    refine (ha.neg.comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hp : plane (0 : Space d) = 0 := by ext x; simp [plane]
    have hh := rescaledEvolution_plane S (inv_pos.mpr ht) one_pos 0 0
    rw [hp] at hh
    simpa using congrArg Neg.neg hh
  linarith [h.liminf_eq,h.limsup_eq]

theorem trap_counterexample (X1 : PerronX1 d) (X2 : StabilityX2 d)
    (X8 : MarkedPoissonX8 d) (hd : 1 ≤ d) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
      @IsProbabilityMeasure Ω m μ ∧ ∃ (H : Ω → Hamiltonian d) (S : Ω → Evolution d),
        @TrapCounterexample d Ω m μ H S ∧ ¬ UniformCoercivity H ∧
          ∀ᵐ ω ∂μ, FailsAtUnitTime (S ω) := by
  obtain ⟨Ω,m,μ,hμ,⟨N⟩⟩ := X8 (trapIntensity d) (trapIntensity_nonneg d)
    (trapIntensity_summable hd)
  letI := m
  letI := hμ
  obtain ⟨H,S,h⟩ := trap_counterexample_of_raw X1 X2 (lipschitz_approximation d) (smooth_kernel d)
    hd N N.stationary_counts
  refine ⟨Ω,m,μ,hμ,H,S,h,?_,?_⟩
  · intro hc
    obtain ⟨R,hR,hr⟩ := hc 2
    letI : NeZero d := ⟨by omega⟩
    obtain ⟨p,hp⟩ := exists_norm_eq (Space d) hR
    obtain ⟨ω,_⟩ := h.oscillates.exists
    linarith [hr ω p 0 hp.ge,(h.range ω p 0).2]
  filter_upwards [h.oscillates] with ω hω
  exact unit_time_failure hω.1 hω.2

end FiniteRange.HJ
