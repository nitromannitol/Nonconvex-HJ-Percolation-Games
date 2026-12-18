import FiniteRange.HJ.Definitions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace FiniteRange.HJ

open Filter
open scoped Topology ContDiff

/-- A smooth, two-periodic oscillator with flat zero and one plateaux near
the even and odd integers, respectively. This is a concrete choice of the
function F in C1. -/
def trapOscillator (r : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.cos (r * Real.pi))

theorem trapOscillator_nonneg (r : ℝ) : 0 ≤ trapOscillator r :=
  Real.smoothTransition.nonneg _

theorem trapOscillator_le_one (r : ℝ) : trapOscillator r ≤ 1 :=
  Real.smoothTransition.le_one _

theorem trapOscillator_periodic : Function.Periodic trapOscillator 2 := by
  intro r
  unfold trapOscillator
  rw [show (r + 2) * Real.pi = r * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi]

theorem trapOscillator_contDiff : ContDiff ℝ ∞ trapOscillator := by
  unfold trapOscillator
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)))

theorem trapOscillator_even {m : ℕ} (hm : Even m) : trapOscillator m = 0 := by
  unfold trapOscillator
  rw [Real.cos_nat_mul_pi, hm.neg_one_pow]
  exact Real.smoothTransition.zero_of_nonpos (by norm_num)

theorem trapOscillator_odd {m : ℕ} (hm : Odd m) : trapOscillator m = 1 := by
  unfold trapOscillator
  rw [Real.cos_nat_mul_pi, hm.neg_one_pow]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The constancy on a neighborhood of every nonnegative integer is essential
at the joining sphere and at the origin of the radial profile. -/
theorem trapOscillator_locally_constant (m : ℕ) :
    trapOscillator =ᶠ[𝓝 (m : ℝ)] fun _ => trapOscillator m := by
  have hc : Continuous (fun r : ℝ => Real.cos (r * Real.pi)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  rcases Nat.even_or_odd m with hm | hm
  · have hev : Real.cos ((m : ℝ) * Real.pi) = 1 := by
      rw [Real.cos_nat_mul_pi, hm.neg_one_pow]
    have he : ∀ᶠ r : ℝ in 𝓝 (m : ℝ), (1 / 2 : ℝ) < Real.cos (r * Real.pi) :=
      hc.continuousAt (Ioi_mem_nhds (show (1 / 2 : ℝ) < Real.cos ((m : ℝ) * Real.pi) by
        rw [hev]; norm_num))
    filter_upwards [he] with r hr
    rw [trapOscillator_even hm]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · have hod : Real.cos ((m : ℝ) * Real.pi) = -1 := by
      rw [Real.cos_nat_mul_pi, hm.neg_one_pow]
    have he : ∀ᶠ r : ℝ in 𝓝 (m : ℝ), Real.cos (r * Real.pi) < -(1 / 2 : ℝ) :=
      hc.continuousAt (Iio_mem_nhds (show Real.cos ((m : ℝ) * Real.pi) < -(1 / 2 : ℝ) by
        rw [hod]; norm_num))
    filter_upwards [he] with r hr
    rw [trapOscillator_odd hm]
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- The momentum profile at a point with largest nearby type `m`. -/
def trapMomentum {d : ℕ} (m : ℕ) (p : Space d) : ℝ :=
  trapOscillator (max ‖p‖ (m : ℝ))

theorem trapMomentum_flat {d : ℕ} {m : ℕ} {p : Space d} (hp : ‖p‖ ≤ m) :
    trapMomentum m p = trapOscillator m := by
  simp [trapMomentum, max_eq_right hp]

theorem trapMomentum_at_radius {d : ℕ} {m j : ℕ} {p : Space d} (hj : j ≤ m)
    (hp : ‖p‖ = m) : trapMomentum j p = trapOscillator m := by
  unfold trapMomentum
  rw [hp, max_eq_left (by exact_mod_cast hj)]

/-- Each possible local type has a globally smooth momentum profile. -/
theorem trapMomentum_contDiff {d : ℕ} (m : ℕ) :
    ContDiff ℝ ∞ (trapMomentum (d := d) m) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  rcases lt_trichotomy ‖p‖ (m : ℝ) with hp | hp | hp
  · have hn : ∀ᶠ x : Space d in 𝓝 p, ‖x‖ < (m : ℝ) :=
      continuous_norm.continuousAt (Iio_mem_nhds hp)
    exact contDiffAt_const.congr_of_eventuallyEq (f₁ := trapMomentum m)
      (by filter_upwards [hn] with x hx; exact trapMomentum_flat hx.le)
  · have hc : Continuous (fun x : Space d => max ‖x‖ (m : ℝ)) :=
      continuous_norm.max continuous_const
    have he := (trapOscillator_locally_constant m)
    have hh : ∀ᶠ x : Space d in 𝓝 p,
        trapOscillator (max ‖x‖ (m : ℝ)) = trapOscillator m := by
      have hmap : Tendsto (fun x : Space d => max ‖x‖ (m : ℝ))
          (𝓝 p) (𝓝 (m : ℝ)) := by
        have hh := hc.continuousAt (x := p)
        change Tendsto _ (𝓝 p) (𝓝 (max ‖p‖ (m : ℝ))) at hh
        simpa [hp] using hh
      exact hmap.eventually he
    exact contDiffAt_const.congr_of_eventuallyEq hh
  · have hp0 : p ≠ 0 := by
      apply norm_ne_zero_iff.mp
      exact (lt_of_le_of_lt (Nat.cast_nonneg m) hp).ne'
    have hc := trapOscillator_contDiff.contDiffAt.comp p (contDiffAt_norm ℝ hp0)
    have hn : ∀ᶠ x : Space d in 𝓝 p, (m : ℝ) < ‖x‖ :=
      continuous_norm.continuousAt (Ioi_mem_nhds hp)
    apply hc.congr_of_eventuallyEq
    filter_upwards [hn] with x hx
    simp [trapMomentum, max_eq_left hx.le]

end FiniteRange.HJ
