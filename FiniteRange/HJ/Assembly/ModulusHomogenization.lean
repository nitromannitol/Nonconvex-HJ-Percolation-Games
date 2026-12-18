import FiniteRange.HJ.Assembly.C2Reduction
import FiniteRange.HJ.MomentumLaw
import FiniteRange.Shared.ModulusMain

/-! G10. Homogenization and the affine tail estimates for a deterministic
momentum modulus, on one event for all uniformly continuous data. -/
open MeasureTheory
namespace FiniteRange.HJ
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → Hamiltonian d}

theorem modulus_affine (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : KernelX9 d) (hd : 2 ≤ d) (h : ModulusHypotheses μ H) :
    ∃ G S U, H =ᵐ[μ] G ∧ ModulusHypotheses μ G ∧ (∀ P ≥ 1, ∃ A ≥ 0, MomentumBound G P A) ∧
      CauchyFamily G S ∧ ModulusConclusion μ S U := by
  obtain ⟨G,he,hg,hb⟩ := bounded_version_modulus (by omega : 0 < d) h
  obtain ⟨F,hf,_,hb',ha⟩ := momentum_approximants X9 hg.randomField hg.regularity hg.coercivity
    hg.stationary hg.finiteRange hb
  obtain ⟨S,U,hs,hu⟩ := modulus_transfer X1 X2 X3 hd hg hb hf hb' ha
  exact ⟨G,S,U,he,hg,hb,hs,hu⟩

theorem modulus_homogenization (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : KernelX9 d) (X9test : TestSmoothingX9 d) (X10 : C2ReductionX10 d)
    (hd : 2 ≤ d) (h : ModulusHypotheses μ H) :
    ∃ S U, ModulusConclusion μ S U ∧ ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (S ω) ∧
      (∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (S ω) ε)) ∧
      UniformAffineConvergence (S ω) U ∧ Homogenizes (S ω) U := by
  obtain ⟨G,S,U,he,hg,hb,hs,hu⟩ := modulus_affine X1 X2 X3 X9 hd h
  refine ⟨S,U,hu,?_⟩
  filter_upwards [he,hu.common] with ω hω hlim
  rw [hω]
  exact ⟨hs.solves ω,fun _ hε => scaledCauchySolution (hs.solves ω) hε,hlim,
    deterministic_homogenization (lipschitz_approximation d) (first_order_reduction X9test X10)
      hs hg.randomField.2 hg.regularity hg.coercivity hb U hu.continuous hu.coercive ω hlim⟩

end FiniteRange.HJ
