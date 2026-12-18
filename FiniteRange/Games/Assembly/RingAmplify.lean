import FiniteRange.Games.Assembly.OneRadius

/-! H8. The separated annuli multiply the previous exponent by L.
Their number absorbs the simultaneous covering of all admissible centers. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem rapid_rings {i : ℕ} {b j : ℝ} (hj : 2 ≤ j)
    (P : Finset (X →+ ℝ)) (hp : ∀ p ∈ P, m.PriorUpper i b p)
    (hb : ∀ p ∈ P, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂μ, ∀ x r s, |((m.game ω).tilt p).reward x r s| ≤ M)
    {L : ℕ → ℝ} (hL : ∀ᶠ n : ℕ in atTop, L n ≤ log n/4) (ht : Tendsto L atTop atTop) :
    Rapid atTop (fun N : ℕ => log N ^ i * L N)
      (fun N => μ.real {ω | ¬m.Rings P (b+1/j) j N (L N) ω}) := by
  intro B hB
  let C := netConstant d*(4*j)^d
  have hj' : 0 < j := by linarith only [hj]
  have hc : 0 ≤ C := by unfold C netConstant; positivity
  have hl : 0 < log (16*j) := log_pos (by linarith only [hj])
  have hpr := m.prior_ring hj P hp hb hL
    (show 0 < 2*(B+C+2*d)*log (16*j) by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop 1),hpr,eventually_gt_atTop 0,
    (ring_min_top hL).eventually (eventually_gt_atTop m.ρ),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with N hn hprob hN hρ hx
  have hx' := one_le_pow₀ (show 1 ≤ log N from hx) (n := i)
  have hpow := zero_le_one.trans hx'
  have hn' : 1 ≤ L N := hn
  refine (m.ring_cover P (b+1/j) hj (by positivity : 0 < (N:ℝ))
    (zero_le_one.trans hn') hρ (show 0 ≤ (B+C)*log N^i by positivity) ?_).trans ?_
  · intro a R hR
    apply (hprob a R hR.1).trans
    rw [exp_le_exp,neg_mul,neg_le_neg_iff]
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ 2*(d:ℝ)) hx'
    linarith only [mul_le_mul_of_nonneg_right hh hl.le]
  · rw [← neg_mul, mul_assoc (-(B+C))]
    exact absorb_count (one_le_mul_of_one_le_of_one_le hx' hn') hc B

end
end FiniteRange.Games.TranslateModel
