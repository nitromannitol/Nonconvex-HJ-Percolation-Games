import FiniteRange.Games.Assembly.DiscreteSupport
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The positive-comparison-cone displacement in Games H9. The relative
radius can be chosen before the large observation scale. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace BigOperators
namespace FiniteRange.Games
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]

/-- A small ball about the sum of the comparison basis vectors has
all its coordinates strictly positive. -/
theorem positive_basis_ball (b : Module.Basis ι ℝ E) :
    ∃ v : E, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball v r, ∀ i, 0 < b.coord i z := by
  classical
  let v := ∑ i, b i
  let C := ⋂ i, {z : E | 0 < b.coord i z}
  have hC : IsOpen C := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (LinearMap.continuous_of_finiteDimensional (b.coord i))
  have hv : v ∈ C := by
    simp [C,v,Module.Basis.coord_apply,Module.Basis.repr_self]
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hC v hv
  exact ⟨v,r,hr,fun z hz i => (mem_iInter.mp (hsub hz)) i⟩

/-- Fix the relative vertex shift and the inner radius before choosing s.
The height modulus applies only to positive basis displacements, but all
sites in the small shifted ball belong to that cone. -/
theorem ordered_vertex_shift (b : Module.Basis ι ℝ E) {A C δ : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ v : E, ∃ a : ℝ, 0 < a ∧ ∀ {X : Type*} (pos : X → E) (center : E)
      (W : X → ℝ) {s R e : ℝ}, 0 < s → s ≤ R → e ≤ δ*s/8 →
      (∀ x, (∀ i, 0 ≤ b.coord i (pos x-center)) → ‖pos x-center‖ ≤ R →
        W x ≤ e+C*‖pos x-center‖) →
      let vertex := center+s • v
      A*‖center-vertex‖ ≤ δ*s/4 ∧
      ∀ x, ‖pos x-vertex‖ < a*s → ‖pos x-center‖ ≤ s ∧ W x < δ*s/4 := by
  obtain ⟨u,r,hr,hcone⟩ := positive_basis_ball b
  let B := ‖u‖+r+1
  have hB : 0 < B := by dsimp [B]; positivity
  let scale := min (1/(4*B)) (δ/(16*(A+C+1)*B))
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hscaleB : scale*B ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (1/(4*B)) (δ/(16*(A+C+1)*B))) hB.le
    change scale*B ≤ _ at hh
    calc
      _ ≤ (1/(4*B))*B := hh
      _ = _ := by field_simp
  have hscalesmall : scale*(A+C+1)*B ≤ δ/16 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1/(4*B)) (δ/(16*(A+C+1)*B)))
      (mul_nonneg (by positivity : 0 ≤ A+C+1) hB.le)
    change scale*((A+C+1)*B) ≤ _ at hh
    calc
      _ = scale*((A+C+1)*B) := by ring
      _ ≤ δ/(16*(A+C+1)*B)*((A+C+1)*B) := hh
      _ = _ := by field_simp
  let v := scale • u
  let a := scale*r/2
  refine ⟨v,a,by dsimp [a]; positivity,?_⟩
  intro X pos center W s R e hs hR he hw
  dsimp only
  let vertex := center+s • v
  have hsv : 0 < s*scale := mul_pos hs hscale
  have hshift : ‖center-vertex‖ = s*scale*‖u‖ := by
    dsimp [vertex,v]
    rw [show center-(center+s • (scale • u)) = -(s • (scale • u)) by abel,
      norm_neg,smul_smul,norm_smul,Real.norm_of_nonneg hsv.le]
  have hAscale : A*scale*‖u‖ ≤ δ/16 := by
    have hh : A*‖u‖ ≤ (A+C+1)*B := by
      dsimp [B]
      nlinarith [norm_nonneg u,mul_nonneg hA hr.le]
    nlinarith [mul_le_mul_of_nonneg_left hh hscale.le]
  constructor
  · change A*‖center-vertex‖ ≤ δ*s/4
    rw [hshift]
    nlinarith [mul_le_mul_of_nonneg_right hAscale hs.le,mul_pos hδ hs]
  intro x hx
  change ‖pos x-vertex‖ < a*s at hx
  let z := (s*scale)⁻¹ • (pos x-center)
  have heq : z-u = (s*scale)⁻¹ • (pos x-vertex) := by
    dsimp [z,vertex,v]
    rw [show pos x-(center+s • (scale • u)) = (pos x-center)-(s • (scale • u)) by abel,
      smul_sub _ (pos x-center),smul_smul s scale,smul_smul,inv_mul_cancel₀ hsv.ne',one_smul]
  have hzn : ‖z-u‖ < r := by
    rw [heq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hsv.le)]
    have hh := mul_lt_mul_of_pos_left hx (inv_pos.mpr hsv)
    have hcalc : (s*scale)⁻¹*(a*s) = r/2 := by dsimp [a]; field_simp
    rw [hcalc] at hh
    linarith
  have hpos : ∀ i, 0 ≤ b.coord i (pos x-center) := by
    intro i
    have hh := hcone z (by simpa [mem_ball,dist_eq_norm] using hzn) i
    dsimp [z] at hh
    rw [map_smul,smul_eq_mul] at hh
    exact (pos_of_mul_pos_right hh (inv_nonneg.mpr hsv.le)).le
  have htriangle := norm_add_le (pos x-vertex) (vertex-center)
  rw [sub_add_sub_cancel,norm_sub_rev vertex center,hshift] at htriangle
  have hrad : ‖pos x-center‖ ≤ scale*B*s := by
    dsimp [a] at hx
    dsimp [B]
    nlinarith [mul_nonneg (mul_nonneg hscale.le hr.le) hs.le,mul_pos hscale hs]
  have hrad' : ‖pos x-center‖ ≤ s := hrad.trans (by nlinarith [mul_le_mul_of_nonneg_right hscaleB hs.le])
  have hCbound : C*scale*B ≤ δ/16 := by
    have hh := mul_le_mul_of_nonneg_right (show C ≤ A+C+1 by linarith) (mul_nonneg hscale.le hB.le)
    nlinarith
  have hW := hw x hpos (hrad'.trans hR)
  have hlinear := mul_le_mul_of_nonneg_left hrad hC
  exact ⟨hrad',by nlinarith [mul_le_mul_of_nonneg_right hCbound hs.le,mul_pos hδ hs]⟩

end
end FiniteRange.Games
