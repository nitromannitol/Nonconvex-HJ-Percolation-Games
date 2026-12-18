import FiniteRange.Shared.ModulusTail
import FiniteRange.Shared.LipschitzApproximation

/-! G10. Application of the approximation lemma to the effective Hamiltonians
and to the probabilities of the large-time errors, before removing null sets. -/
open MeasureTheory Filter Set Topology
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Ω → Hamiltonian d} {G : ℕ → Ω → Hamiltonian d}

structure ModulusConclusion (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Evolution d) (U : Space d → ℝ) : Prop where
  continuous : Continuous U
  coercive : ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p
  later : LaterBound μ S U
  levels : ∀ n (hn : n ≠ 0), levelU μ hn (affineField S) = U ∧ levelV μ hn (affineField S) = U
  common : ∀ᵐ ω ∂μ, UniformAffineConvergence (S ω) U

theorem modulus_transfer (X1 : PerronX1 d) (X2 : StabilityX2 d) (X3 : ConeComparisonX3 d)
    (hd : 2 ≤ d) (h : ModulusHypotheses μ H)
    (hb : ∀ P ≥ 1, ∃ A ≥ 0, MomentumBound H P A)
    (hg : ∀ j, StandingHypotheses μ (G j))
    (hb' : ∀ P ≥ 1, ∃ A ≥ 0, ∀ j, MomentumBound (G j) P A)
    (ha : ∀ P ≥ (1:ℝ), ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ j ω p x, ‖p‖ ≤ P → |G j ω p x-H ω p x| ≤ e j) :
    ∃ S U, CauchyFamily H S ∧ ModulusConclusion μ S U := by
  let hL := lipschitz_approximation d
  obtain ⟨S,hs⟩ := coercive_CauchyFamily X1 X2 hL H h.randomField.2 h.coercivity h.regularity hb
  have hfg (j) := coercive_CauchyFamily X1 X2 hL (G j) (hg j).randomField.2
    (hg j).coercivity (hg j).regularity.modulus (by
      intro P hp
      obtain ⟨A,hA,hh⟩ := hb' P hp
      exact ⟨A,hA,hh j⟩)
  choose F hf using hfg
  have hcl : CloseHamiltonians H G := by
    intro P _
    obtain ⟨e,he,ht,hh⟩ := ha (max 1 P) (le_max_left _ _)
    refine ⟨e,he,ht,?_⟩
    intro j ω p x hp
    rw [abs_sub_comm]
    exact hh j ω p x (hp.trans (le_max_right _ _))
  have hc := close_planes hcl hs hf fun j => (hg j).regularity.modulus
  let V := fun j => levelU μ one_ne_zero (affineField (F j))
  have hv (j) : AffineConclusion μ (F j) (V j) := affine_from_evolution X3 hd (hg j) (hf j).data
  have hvc (j) : Continuous (V j) :=
    (((hf j).data.law X3 (hg j).randomField (hg j).regularity (hg j).stationary).levels one_ne_zero).1
  obtain ⟨U,hl,hu⟩ := common_limit hc hv
  obtain ⟨_,hω⟩ := hu.exists
  have ht := transfer_later hc hv hl
  exact ⟨S,U,hs,uniform_limit_continuous hvc hl,
    effective_coercivity h.coercivity h.regularity hs hω,ht,fun _ hn => ht.levels hn,hu⟩

end FiniteRange.HJ
