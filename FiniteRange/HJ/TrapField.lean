import FiniteRange.HJ.TrapProfile
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory
open scoped ContDiff

variable {d : ℕ}

local instance : (volume : Measure (Space d)).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ (E := Space d)).measurePreserving.map_eq⟩

/-- A marked spatial point configuration, with integer types. The construction
uses only marks at least two. -/
abbrev TrapConfiguration (d : ℕ) := ℕ → Set (Space d)

def nearbyTypes (ξ : TrapConfiguration d) (y : Space d) (R : ℝ) : Set ℕ :=
  {m | 2 ≤ m ∧ ∃ z ∈ ξ m, ‖z - y‖ < R}

/-- Local boundedness of the marks follows from local finiteness of the
marked Poisson process. -/
def LocallyBoundedTypes (ξ : TrapConfiguration d) : Prop :=
  ∀ y R, BddAbove (nearbyTypes ξ y R)

/-- The largest type in the radius-one-quarter ball, zero when empty. -/
def largestType (ξ : TrapConfiguration d) (y : Space d) : ℕ :=
  sSup (nearbyTypes ξ y (1/4))

theorem largestType_le_iff {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ)
    (y : Space d) (m : ℕ) :
    largestType ξ y ≤ m ↔ ∀ j ∈ nearbyTypes ξ y (1/4), j ≤ m := by
  unfold largestType
  exact ⟨fun h j hj => (le_csSup (hξ y _) hj).trans h, fun h => csSup_le' h⟩

theorem le_largestType {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ)
    {y z : Space d} {m : ℕ} (hm : 2 ≤ m) (hz : z ∈ ξ m) (hzy : ‖z - y‖ < 1/4) :
    m ≤ largestType ξ y := le_csSup (hξ y _) ⟨hm, z, hz, hzy⟩

/-- Largest-type indicator is measurable in the spatial variable. The
event that a larger type is present is an open union of balls. -/
theorem measurable_largestType {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ) :
    Measurable (largestType ξ) := by
  apply measurable_of_Iic
  intro n
  let U : ℕ → Set (Space d) := fun m =>
    if n < m ∧ 2 ≤ m then ⋃ z : ξ m, Metric.ball (z : Space d) (1/4) else ∅
  have hopen : ∀ m, IsOpen (U m) := by
    intro m
    unfold U
    split_ifs
    · exact isOpen_iUnion (fun _ => Metric.isOpen_ball)
    · exact isOpen_empty
  have he : largestType ξ ⁻¹' Iic n = (⋃ m, U m)ᶜ := by
    ext y
    constructor
    · intro hy
      have hle := (largestType_le_iff hξ y n).mp hy
      intro hbad
      obtain ⟨m, hm⟩ := mem_iUnion.mp hbad
      by_cases hj : n < m ∧ 2 ≤ m
      · rw [show U m = ⋃ z : ξ m, Metric.ball (z : Space d) (1/4) by simp [U, hj]] at hm
        obtain ⟨z, hz⟩ := mem_iUnion.mp hm
        have hdist : ‖(z : Space d) - y‖ < 1/4 := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
        exact hj.1.not_ge (hle m ⟨hj.2, z, z.property, hdist⟩)
      · simp [U, hj] at hm
    · intro hy
      apply (largestType_le_iff hξ y n).mpr
      intro m hm
      by_contra! hmn
      obtain ⟨hm2, z, hz, hdist⟩ := hm
      apply hy
      refine mem_iUnion.mpr ⟨m, ?_⟩
      rw [show U m = ⋃ z : ξ m, Metric.ball (z : Space d) (1/4) by simp [U, hmn, hm2]]
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hdist⟩
  rw [he]
  exact (isOpen_iUnion hopen).measurableSet.compl

/-- The C∞ probability density used in the spatial convolution of C1. -/
structure TrapKernel (d : ℕ) where
  φ : Space d → ℝ
  smooth : ContDiff ℝ ∞ φ
  nonnegative : ∀ x, 0 ≤ φ x
  compact : HasCompactSupport φ
  outside : ∀ x, (1/8 : ℝ) ≤ ‖x‖ → φ x = 0
  mass : ∫ x, φ x = 1

theorem TrapKernel.integrable_translate (K : TrapKernel d) (x : Space d) :
    Integrable (fun y => K.φ (x - y)) :=
  (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
    (K.smooth.continuous.integrable_of_hasCompactSupport K.compact)

theorem TrapKernel.mass_translate (K : TrapKernel d) (x : Space d) :
    ∫ y, K.φ (x - y) = 1 := by
  calc
    _ = ∫ y, K.φ y :=
      (volume.measurePreserving_sub_left x).integral_comp (measurableEmbedding_subLeft x) K.φ
    _ = 1 := K.mass

/-- C1's actual spatial convolution of the largest-type radial profiles. -/
def trapHamiltonian (K : TrapKernel d) (ξ : TrapConfiguration d) : Hamiltonian d :=
  fun p x => ∫ y, K.φ (x - y) * trapMomentum (largestType ξ y) p

theorem trapHamiltonian_integrable (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) (p x : Space d) :
    Integrable (fun y => K.φ (x - y) * trapMomentum (largestType ξ y) p) := by
  apply (K.integrable_translate x).mono
  · have hm : Measurable (fun m : ℕ => trapMomentum m p) := measurable_of_countable _
    exact (((K.smooth.continuous.comp (continuous_const.sub continuous_id)).measurable).mul
      (hm.comp (measurable_largestType hξ))).aestronglyMeasurable
  · apply ae_of_all
    intro y
    unfold trapMomentum
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonnegative _),
      abs_of_nonneg (trapOscillator_nonneg _)]
    exact mul_le_of_le_one_right (K.nonnegative _) (trapOscillator_le_one _)

/-- Averaging the largest-type profiles gives values in the exact interval
[0,1]. -/
theorem trapHamiltonian_range (K : TrapKernel d) {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) (p x : Space d) :
    0 ≤ trapHamiltonian K ξ p x ∧ trapHamiltonian K ξ p x ≤ 1 := by
  unfold trapHamiltonian
  constructor
  · apply integral_nonneg
    intro y
    exact mul_nonneg (K.nonnegative _) (trapOscillator_nonneg _)
  · rw [← K.mass_translate x]
    apply integral_mono (trapHamiltonian_integrable K hξ p x) (K.integrable_translate x)
    intro y
    exact mul_le_of_le_one_right (K.nonnegative _) (trapOscillator_le_one _)

/-- Absence of higher types in the enlarged observation ball implies that
every convolution argument at an interior point sees only types ≤ m. -/
theorem largestType_le_on_trap {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ)
    {m : ℕ} {T : ℝ} {x y v : Space d}
    (hy : ‖y - x‖ < T) (hv : ‖y - v‖ < 1/8)
    (hhigh : ∀ j > m, ∀ z ∈ ξ j, T + 1 ≤ ‖z - x‖) :
    largestType ξ v ≤ m := by
  apply (largestType_le_iff hξ v m).mpr
  intro j hj
  obtain ⟨_, z, hz, hzv⟩ := hj
  by_contra! hjm
  have hdist := hhigh j hjm z hz
  have h₁ := norm_add_le (z - v) (v - y)
  rw [show z - v + (v - y) = z - y by abel, norm_sub_rev v y] at h₁
  have h₂ := norm_add_le (z - y) (y - x)
  rw [show z - y + (y - x) = z - x by abel] at h₂
  linarith

/-- The off-center cone slopes see the oscillator's value at the dominant
type throughout the cylinder. -/
theorem trapHamiltonian_radial_value (K : TrapKernel d)
    {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ) {m : ℕ}
    {T : ℝ} {x y p : Space d} (hy : ‖y - x‖ < T) (hp : ‖p‖ = m)
    (hhigh : ∀ j > m, ∀ z ∈ ξ j, T + 1 ≤ ‖z - x‖) :
    trapHamiltonian K ξ p y = trapOscillator m := by
  have he : (fun v => K.φ (y - v) * trapMomentum (largestType ξ v) p) =
      fun v => K.φ (y - v) * trapOscillator m := by
    funext v
    by_cases hv : ‖y - v‖ < 1/8
    · rw [trapMomentum_at_radius (largestType_le_on_trap hξ hy hv hhigh) hp]
    · rw [K.outside _ (le_of_not_gt hv), zero_mul, zero_mul]
  unfold trapHamiltonian
  rw [he, integral_mul_const, K.mass_translate, one_mul]

/-- At the type-m point the whole momentum ball is on the constant
plateau, which is the cusp test in C2. -/
theorem trapHamiltonian_center_value (K : TrapKernel d)
    {ξ : TrapConfiguration d} (hξ : LocallyBoundedTypes ξ) {m : ℕ}
    {T : ℝ} {x z p : Space d} (hm : 2 ≤ m) (hz : z ∈ ξ m)
    (hzx : ‖z - x‖ < T) (hp : ‖p‖ ≤ m)
    (hhigh : ∀ j > m, ∀ w ∈ ξ j, T + 1 ≤ ‖w - x‖) :
    trapHamiltonian K ξ p z = trapOscillator m := by
  have he : (fun v => K.φ (z - v) * trapMomentum (largestType ξ v) p) =
      fun v => K.φ (z - v) * trapOscillator m := by
    funext v
    by_cases hv : ‖z - v‖ < 1/8
    · have hlow := le_largestType hξ hm hz (hv.trans (by norm_num : (1/8 : ℝ) < 1/4))
      have hu := largestType_le_on_trap hξ hzx hv hhigh
      rw [le_antisymm hu hlow, trapMomentum_flat hp]
    · rw [K.outside _ (le_of_not_gt hv), zero_mul, zero_mul]
  unfold trapHamiltonian
  rw [he, integral_mul_const, K.mass_translate, one_mul]

end FiniteRange.HJ
