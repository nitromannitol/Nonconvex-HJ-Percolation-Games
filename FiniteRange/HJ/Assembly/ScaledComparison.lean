import FiniteRange.HJ.CauchyFamily
import FiniteRange.HJ.ScaledSolution

/-! D5. Plane comparison on the closed radius M h ball, at every
macroscopic scale ε, with a deterministic common speed. -/
open Metric
namespace FiniteRange.HJ
variable {Ω : Type*} {d : ℕ} {H : Ω → Hamiltonian d} {S : Ω → Evolution d}

theorem CauchyFamily.scaled_comparison (hS : CauchyFamily H S) (X3 : ConeComparisonX3 d)
    (hc : ∀ ω, Continuous (Function.uncurry (H ω))) (hreg : UniformRegularity H)
    {P : ℝ} (hP : 0 ≤ P) :
    ∃ M ≥ (1:ℝ), ∀ ω ε, 0 < ε → ∀ g, SpatialLipschitz P g →
      ∀ s h : ℝ, 0 ≤ s → 0 < h → ∀ x q, ‖q‖ ≤ P → ∀ a b,
      (∀ y ∈ closedBall x (M*h),
        a ≤ rescaledEvolution (S ω) ε s g y - plane q (y-x) ∧
        rescaledEvolution (S ω) ε s g y - plane q (y-x) ≤ b) →
      a ≤ rescaledEvolution (S ω) ε (s+h) g x +
        h*affineDecrease (S ω) (h/ε) (ε⁻¹ • x) q ∧
      rescaledEvolution (S ω) ε (s+h) g x +
        h*affineDecrease (S ω) (h/ε) (ε⁻¹ • x) q ≤ b := by
  obtain ⟨L,_,_,_,hsp,_⟩ := hS.bound P hP
  obtain ⟨M,hM,_,_,_,_,_,_,_,_,hloc⟩ :=
    hS.localOrder X3 hc hreg (max P L) (hP.trans (le_max_left _ _))
  refine ⟨M,hM,?_⟩
  intro ω ε hε g hg s h hs hh x q hq a b hbase
  let f := fun y => g (ε • y)/ε
  let z := ε⁻¹ • x
  have hz : ε • z = x := smul_inv_smul₀ hε.ne' x
  have hfg : SpatialLipschitz P f := scaledDatum_lipschitz hε hg
  have hfg' : SpatialLipschitz (max P L) (S ω (s/ε) f) := fun y y' =>
    (hsp ω f hfg _ (div_nonneg hs hε.le) y y').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hmic (y) (hy : y ∈ closedBall z (M*(h/ε))) :
      a/ε ≤ S ω (s/ε) f y - plane q (y-z) ∧ S ω (s/ε) f y - plane q (y-z) ≤ b/ε := by
    have hmem : ε • y ∈ closedBall x (M*h) := by
      rw [mem_closedBall,← hz,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hε.le]
      rw [mem_closedBall,dist_eq_norm,← mul_div_assoc,le_div_iff₀ hε,mul_comm] at hy
      exact hy
    have hval : rescaledEvolution (S ω) ε s g (ε • y) - plane q (ε • y-x) =
        ε*(S ω (s/ε) f y - plane q (y-z)) := by
      rw [rescaledEvolution,inv_smul_smul₀ hε.ne',mul_sub,← plane_smul,smul_sub,hz]
    have hbb := hbase _ hmem
    rw [hval] at hbb
    rw [div_le_iff₀ hε,le_div_iff₀ hε]
    constructor <;> linarith [hbb.1,hbb.2]
  have hr := affine_comparison (div_nonneg hs hε.le) (div_pos hh hε)
    (hS.adds ω) (hS.semigroup ω) (hloc ω) (spatialLipschitz_uniformContinuous hP hfg)
    hfg' z q (hq.trans (le_max_left _ _)) (fun y hy => (hmic y hy).1) (fun y hy => (hmic y hy).2)
  have he : rescaledEvolution (S ω) ε (s+h) g x + h*affineDecrease (S ω) (h/ε) z q =
      (S ω (s/ε+h/ε) f z + h/ε*affineDecrease (S ω) (h/ε) z q)*ε := by
    unfold rescaledEvolution
    rw [add_div,add_mul,mul_right_comm (h/ε),div_mul_cancel₀ _ hε.ne']
    exact congrArg (· + _) (mul_comm _ _)
  rw [he]
  exact ⟨(div_le_iff₀ hε).mp hr.1,(le_div_iff₀ hε).mp hr.2⟩

end FiniteRange.HJ
