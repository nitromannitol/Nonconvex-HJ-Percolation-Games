import FiniteRange.Games.DiagonalEdgeLaw

/-! Actual marginal probabilities of the common coupled site and
undirected edge Bernoulli fields. -/

open MeasureTheory Set

namespace FiniteRange.Games

noncomputable section

theorem unitUniform_below (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    unitUniform (Iic θ)=ENNReal.ofReal θ := by
  rw [unitUniform,Measure.restrict_apply measurableSet_Iic]
  have h : Iic θ∩Icc (0:ℝ) 1=Icc 0 θ := by
    ext u
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    constructor
    · rintro ⟨hu,h₁,h₂⟩; exact ⟨h₁,hu⟩
    · rintro ⟨h₁,h₂⟩; exact ⟨h₂,h₁,h₂.trans hθ.2⟩
  rw [h,Real.volume_Icc,sub_zero]

theorem uniformLabels_below (X : Type*) (x : X) (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
    uniformLabels X {ω | ω x≤θ}=ENNReal.ofReal θ := by
  change uniformLabels X ((fun ω => ω x) ⁻¹' Iic θ)=_
  rw [← Measure.map_apply (measurable_pi_apply x) measurableSet_Iic]
  exact (congrArg (fun μ : Measure ℝ => μ (Iic θ))
    (Measure.infinitePi_map_eval (fun _ : X => unitUniform) x)).trans (unitUniform_below θ hθ)

theorem densityField_one_probability (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) (x : Site 2) (i j : Bool) :
    uniformLabels (Site 2) {ω | densityField θ ω x i j=1}=ENNReal.ofReal θ := by
  have h : {ω | densityField θ ω x i j=1}={ω : Site 2→ℝ | ω x≤θ} := by
    ext ω
    simp [densityField,densityPayment]
  rw [h]
  exact uniformLabels_below _ _ θ hθ

theorem edgeDensity_one_probability (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) (x : Site 2) (i j : Bool) :
    edgeLabelLaw {ω | edgeDensityField θ ω x i j=1}=ENNReal.ofReal θ := by
  have h : {ω | edgeDensityField θ ω x i j=1}={ω : EdgeLabels | ω (diagonalEdgeIndex x i j)≤θ} := by
    ext ω
    simp [edgeDensityField]
  rw [h]
  exact uniformLabels_below _ _ θ hθ

end
end FiniteRange.Games
