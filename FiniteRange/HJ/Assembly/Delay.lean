import FiniteRange.HJ.TrapLawDelay
import FiniteRange.HJ.TrapCounterexample
import FiniteRange.HJ.Assembly.SmoothKernel
import FiniteRange.HJ.Assembly.MarkedStationary
import FiniteRange.Shared.LipschitzApproximation

/-! C3. The coercivity, range, smoothness and Lipschitz estimates
are uniform in the delay scale, which is chosen before sampling. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ContDiff
namespace FiniteRange.HJ
variable {d : ℕ}

structure DelayedLimit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Hamiltonian d) (S : Ω → Evolution d) (Cp Cx : ℝ≥0) (t₂ ξ : ℝ) : Prop where
  hypotheses : StandingHypotheses μ H
  smooth : ∀ z, ContDiff ℝ ∞ (Function.uncurry (H z))
  momentum : ∀ z x, LipschitzWith Cp (fun p => H z p x)
  spatial : ∀ z p, LipschitzWith Cx (H z p)
  lower : ∀ z p x, ‖p‖-5 ≤ H z p x
  bounds : ∀ P ≥ 1, MomentumBound H P (P+1)
  dependence : ∀ E F, SeparatedBy (3/4) E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ
  solution : CauchyFamily H S
  limit : ∀ᵐ z ∂μ, Tendsto (fun t : ℝ => affineDecrease (S z) t 0 0) atTop (𝓝 1)
  delay : ENNReal.ofReal (1-ξ) ≤ μ {z | ∀ t, 0 < t → t ≤ t₂ → affineDecrease (S z) t 0 0 = 0}

theorem delayed_convergence (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X8 : MarkedPoissonX8 d) (hd : 1 ≤ d) :
    ∃ Cp Cx : ℝ≥0, ∀ tstar ξ : ℝ, 0 < ξ → ξ < 1 →
      ∃ t₂ ≥ tstar, ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : @Measure Ω m),
        @IsProbabilityMeasure Ω m μ ∧ ∃ H S, @DelayedLimit d Ω m μ H S Cp Cx t₂ ξ := by
  obtain ⟨K⟩ := trapKernel_of_X9 (smooth_kernel d)
  obtain ⟨Cp,Cx,hLip⟩ := coerciveTrap_global_moduli K
  refine ⟨Cp,Cx,?_⟩
  intro tstar ξ hξ _
  obtain ⟨R,hR,ht,hc⟩ := trapDelay_choose_scale K hd tstar ξ hξ
  have hI := twoTypeIntensity_nonneg (show 0 ≤ R by linarith) d
  have hs := twoTypeIntensity_summable d R
  obtain ⟨Ω,m,μ,hμ,⟨N⟩⟩ := X8 _ hI hs
  letI := m
  letI := hμ
  obtain ⟨Q,_⟩ := N.goodVersion hI hs N.stationary_counts
  obtain ⟨S,hS,hh,hl,hdelay⟩ := coercive_trap_law_delay X1 X2 X3 (lipschitz_approximation d)
    hd K R hR Q
  refine ⟨R^3,ht,Ω,m,μ,hμ,_,S,hh,fun z => coerciveTrap_contDiff K (Q.locallyBounded z),
    fun z => (hLip _ (Q.locallyBounded z)).1,fun z => (hLip _ (Q.locallyBounded z)).2,
    fun z => coerciveTrap_lower K (Q.locallyBounded z),(coerciveTrap_standing K Q).2,?_,
    hS,hl,(ENNReal.ofReal_le_ofReal (sub_le_sub_left hc 1)).trans hdelay⟩
  intro E F hsep
  have hi := trap_range_bound Q K E F hsep
  rw [Indep_iff] at hi ⊢
  exact fun A B hA hB => hi A B (augmentTrap_sigma_le _ E _ hA) (augmentTrap_sigma_le _ F _ hB)

end FiniteRange.HJ
