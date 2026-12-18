import FiniteRange.HJ.TrapScales
import Mathlib.Order.LiminfLimsup

noncomputable section

namespace FiniteRange.HJ

open Filter MeasureTheory
open scoped Topology

/-- The even observation indices escape to infinity. -/
theorem even_indices_tendsto : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id

/-- The odd observation indices escape to infinity. -/
theorem odd_indices_tendsto : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by omega) tendsto_id

/-- The deterministic alternating observation estimates in H2 imply both
extremal limit values over all real times, not just the selected sequence. -/
theorem trap_oscillation {b : ℝ → ℝ}
    (hbound : ∀ t > 0, 0 ≤ b t ∧ b t ≤ 1)
    (happrox : ∀ᶠ m in atTop,
      |b (trapTime m) - trapOscillator m| ≤ (m : ℝ) / trapScale m) :
    Filter.liminf b atTop = 0 ∧ Filter.limsup b atTop = 1 := by
  have hEven : Tendsto (fun n : ℕ => b (trapTime (2 * n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he := (trap_relative_error_tendsto.comp even_indices_tendsto).eventually
      (Iio_mem_nhds hε)
    filter_upwards [even_indices_tendsto.eventually happrox, he] with n hn he'
    have hpar : Even (2 * n) := ⟨n, by omega⟩
    rw [trapOscillator_even hpar] at hn
    rw [Real.dist_eq]
    exact hn.trans_lt he'
  have hOdd : Tendsto (fun n : ℕ => b (trapTime (2 * n + 1))) atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he := (trap_relative_error_tendsto.comp odd_indices_tendsto).eventually
      (Iio_mem_nhds hε)
    filter_upwards [odd_indices_tendsto.eventually happrox, he] with n hn he'
    have hpar : Odd (2 * n + 1) := ⟨n, by omega⟩
    rw [trapOscillator_odd hpar] at hn
    rw [Real.dist_eq]
    exact hn.trans_lt he'
  have hlower : ∀ᶠ t : ℝ in atTop, 0 ≤ b t :=
    (eventually_gt_atTop 0).mono fun t ht => (hbound t ht).1
  have hupper : ∀ᶠ t : ℝ in atTop, b t ≤ 1 :=
    (eventually_gt_atTop 0).mono fun t ht => (hbound t ht).2
  constructor
  · apply le_antisymm
    · apply liminf_le_of_le ⟨0, hlower⟩
      intro a ha
      exact ge_of_tendsto hEven ((trapTime_tendsto.comp even_indices_tendsto).eventually ha)
    · exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop hupper) hlower
  · apply le_antisymm
    · exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop hlower) hupper
    · apply le_limsup_of_le ⟨1, hupper⟩
      intro a ha
      exact le_of_tendsto hOdd ((trapTime_tendsto.comp odd_indices_tendsto).eventually ha)

/-- Once the local trap estimate has been proved on the good events, the
summable bounds imply the almost-sure H2 limits on one event. -/
theorem trap_oscillation_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (hd : 1 ≤ d) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (E : ℕ → Set Ω) (b : Ω → ℝ → ℝ)
    (hE : ∀ m, μ (E m) ≤ ENNReal.ofReal
      (C * ((m : ℝ) * trapScale m) ^ d * Real.exp (-a * trapScale m ^ d) +
        C * (m : ℝ) ^ d / trapScale m ^ d))
    (hbound : ∀ᵐ ω ∂μ, ∀ t > 0, 0 ≤ b ω t ∧ b ω t ≤ 1)
    (htrap : ∀ ω, ∀ m ≥ 2, ω ∉ E m →
      |b ω (trapTime m) - trapOscillator m| ≤ (m : ℝ) / trapScale m) :
    ∀ᵐ ω ∂μ, Filter.liminf (b ω) atTop = 0 ∧ Filter.limsup (b ω) atTop = 1 := by
  filter_upwards [hbound, trap_eventually_good μ hd ha hC E hE] with ω hw hgood
  apply trap_oscillation hw
  filter_upwards [hgood, eventually_ge_atTop 2] with m hm hm2
  exact htrap ω m hm2 hm

end FiniteRange.HJ
