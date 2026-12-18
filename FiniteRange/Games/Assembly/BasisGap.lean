import FiniteRange.Games.Assembly.LiftGap
import FiniteRange.Games.SpatialTrials
import FiniteRange.Games.MoveLattice

/-! A comparison basis contains a transversely nonzero vector.
The ordered test pair lies at sublinear separation along that basis. -/
open Filter MeasureTheory Topology
namespace FiniteRange.Games.Counterexample
variable {p : unitInterval} {w : ℕ → ℕ} {d : ℕ} {ι : Type*}

def transverseForm (d : ℕ) : Site (d+2) →ₗ[ℤ] ℤ where
  toFun f := transverse (planePart f)
  map_add' f g := by simp [transverse,planePart]; ring
  map_smul' n f := by simp [transverse,planePart,mul_sub]

theorem exists_transverse (b : Module.Basis ι ℤ (Site (d+2))) :
    ∃ i, transverse (planePart (b i)) ≠ 0 := by
  by_contra! h
  have he : transverseForm d = 0 := b.ext fun i => h i
  have ht := DFunLike.congr_fun he (coordinateStep (firstCoordinate d))
  change transverse (planePart (coordinateStep (firstCoordinate d))) = 0 at ht
  simp [transverse,planePart,coordinateStep,firstCoordinate,secondCoordinate] at ht

theorem ordered_test_gap (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (f : Site (d+2)) (hf : transverse (planePart f) ≠ 0) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, Even (m:ℤ) →
      c ≤ (bondLaw (Site (d+2)) p).real {ω | ∀ rule,
        (1:ℝ)/4 ≤ (game (planeJump d) ω).average rule (12*m) 0 -
          (game (planeJump d) ω).average rule (12*m) ((6*roundedWidth (w m)) • f)} := by
  obtain ⟨c,hc,hLong⟩ := longTest_positive_probability p w h₁₀ (L := 12) (by norm_num)
  obtain ⟨c',hc',hShort⟩ := shortTest_positive_probability p w h₁₀ h₁₂ (L := 12) (by norm_num)
  refine ⟨c*c',mul_pos hc hc',?_⟩
  filter_upwards [hLong,hShort,h₁₀.width_tendsto.eventually (eventually_ge_atTop 16),
    eventually_gt_atTop 0] with m hL hS hw hm he
  let a : ℤ := stripOffset (w m)
  let W : ℤ := roundedWidth (w m)
  have ha : 1 < a := by unfold a stripOffset; omega
  have hw' : 0 < W := by unfold W roundedWidth; omega
  have haw : a ≤ W := by unfold a W stripOffset roundedWidth; omega
  let y := (6*roundedWidth (w m)) • f
  have hsep : 2*(a+W) < |transverse (planePart (0 : Site (d+2)))-transverse (planePart y)| := by
    have ht : 1 ≤ |transverse (planePart f)| := by
      rcases lt_or_gt_of_ne hf with h|h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have hy : planePart y = (6*roundedWidth (w m)) • planePart f := by
      ext <;> simp [y,planePart]
    rw [hy,transverse_nsmul,show transverse (planePart (0 : Site (d+2))) = 0 by rfl,
      zero_sub,abs_neg,abs_mul]
    push_cast
    rw [abs_of_nonneg (by positivity : 0 ≤ (6:ℤ)*(roundedWidth (w m):ℤ))]
    change 2*(a+W) < 6*W*|transverse (planePart f)|
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*W)]
  have hgap := lifted_gap p (m := (m:ℤ)) ha hw'.le (by exact_mod_cast hm) 0 y hsep
  rw [show (12*(m:ℤ)).toNat = 12*m by omega] at hgap
  exact (mul_le_mul (hL he) (hS he) hc'.le measureReal_nonneg).trans hgap

end FiniteRange.Games.Counterexample
