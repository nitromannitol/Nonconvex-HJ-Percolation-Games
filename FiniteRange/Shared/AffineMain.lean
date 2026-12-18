import FiniteRange.Shared.PlaneBarrier
import FiniteRange.Shared.BoundedVersion
import FiniteRange.HJ.CauchyFamily
import FiniteRange.HJ.ScaledSolution

/-! Proposition 2.5 with the standing hypotheses. The version G equal to
H almost surely makes the uniform estimates valid even on exceptional
samples. No estimates are assumed on the original exceptional samples. -/
open Set Metric MeasureTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

theorem CauchyFamily.data (h : CauchyFamily H S) : EvolutionData H S := by
  refine ⟨h.solves,h.adds,h.semigroup,?_⟩
  intro P hP
  obtain ⟨L,A,hL,hA,hs,ht⟩ := h.bound P (zero_le_one.trans hP)
  exact ⟨A,L,hA,hL,fun ω g hg => ⟨hs ω g hg,ht ω g hg⟩⟩

theorem CauchyFamily.plane_bound (h : CauchyFamily H S) (ω : Ω) (p : Space d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t > 0, ∀ x, |affineDecrease (S ω) t x p| ≤ A := by
  obtain ⟨_,A,_,hA,_,htm⟩ := h.bound _ (norm_nonneg p)
  refine ⟨A,hA,?_⟩
  intro t ht x
  have hm := htm ω _ (plane_lipschitz (p := p) le_rfl) x 0 t le_rfl ht.le
  rw [(h.semigroup ω).1 _ (spatialLipschitz_uniformContinuous (norm_nonneg p)
    (plane_lipschitz le_rfl)),zero_sub,abs_neg,abs_of_pos ht] at hm
  rwa [affineDecrease,decrease,abs_div,abs_of_pos ht,div_le_iff₀ ht]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem affine_main (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (X9 : ApproximationX9 d) (hd : 2 ≤ d) (hf : StandingHypotheses μ H) :
    ∃ (G : Ω → Hamiltonian d) (S : Ω → Evolution d) (U : Space d → ℝ),
      H =ᵐ[μ] G ∧ StandingHypotheses μ G ∧ (∀ P ≥ 1, ∃ A ≥ 0, MomentumBound G P A) ∧
      CauchyFamily G S ∧ AffineConclusion μ S U ∧
      ∀ᵐ ω ∂μ, SolvesCauchy (H ω) (S ω) ∧ UniformAffineConvergence (S ω) U ∧
        ∀ ε > 0, SolvesCauchy (rescaledHamiltonian (H ω) ε) (rescaledEvolution (S ω) ε) := by
  obtain ⟨G,he,hg,hb⟩ := bounded_version (by omega : 0 < d) hf
  obtain ⟨F,hF⟩ := coercive_CauchyFamily X1 X2 X9 G hg.randomField.2 hg.coercivity
    hg.regularity.modulus hb
  have h := affine_from_evolution X3 hd hg hF.data
  refine ⟨G,F,_,he,hg,hb,hF,h,?_⟩
  filter_upwards [he,h.common] with ω hω hlim
  rw [hω]
  exact ⟨hF.solves ω,hlim,fun _ hε => scaledCauchySolution (hF.solves ω) hε⟩

end FiniteRange.HJ
