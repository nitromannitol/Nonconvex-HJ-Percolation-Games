import FiniteRange.Games.Tests
import FiniteRange.Games.BlockLimit
import Mathlib.Algebra.Order.Ring.Pow

/-! C5: both normalized evaluations at the same deterministic scale. -/

namespace FiniteRange.Games.Counterexample

noncomputable section

theorem longTest_values (ω : BondField PlaneSite) {a W m L H : ℤ}
    (hH : 0 ≤ H) (ha : H < a) (hm : H < m) (hL : 0 ≤ L)
    (hLM : H ≤ L*m) (h : LongTest ω a W m L)
    (rule : Rule) (x : PlaneSite) (hx : |transverse x| ≤ H) (ht : |height x| ≤ H)
    {n : ℕ} (hn : 0 < n) (hτ : (2*m+H).toNat ≤ n) (hb : n ≤ (L*m-H).toNat)
    {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) :
    1-((2*m+H).toNat:ℝ)/n ≤ (game upward ω).average rule n x ∧
      (1-rate)^(2*m+H).toNat * (1-(1-rate)^(L*m-H).toNat) ≤
        (game upward ω).discountValue rule rate x := by
  let τ := (2*m+H).toNat
  let b := (L*m-H).toNat
  have henc := longTest_forces ω hH ha hm hL hLM h x hx ht
  have henc' : EncounterWithin upward (fun y => HasDescent upward ω y (n-τ)) x τ :=
    EncounterWithin.weaken upward (fun y hy => HasDescent.prefix upward ω (by omega : n-τ≤b) hy) τ x henc
  have htot := encounter_total_lower upward ω rule τ (n-τ) x henc'
  rw [Nat.add_sub_of_le hτ,Nat.cast_sub hτ] at htot
  constructor
  · unfold Game.average
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply (le_div_iff₀ hn').mpr
    change (1-(τ:ℝ)/n)*n ≤ (game upward ω).total rule n x
    calc
      _ = (n:ℝ)-τ := by field_simp
      _ ≤ _ := htot
  · exact encounter_discount_lower upward ω rule hr hr' τ b x henc

theorem shortTest_values (ω : BondField PlaneSite) {a W m L H : ℤ}
    (hH : 0 ≤ H) (ha : H+1 < a) (hW : 0 ≤ W) (hm : H < m) (hL : 0 ≤ L)
    (hLM : H ≤ L*m) (h : ShortTest ω a W m L)
    (rule : Rule) (x : PlaneSite) (hx : |transverse x| ≤ H) (ht : |height x| ≤ H)
    {n : ℕ} (hn : 0 < n) (hb : n ≤ (L*m-H).toNat)
    {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) :
    (game upward ω).average rule n x ≤ 1/2+((2*m+H).toNat:ℝ)/(2*n) ∧
      (game upward ω).discountValue rule rate x ≤
        1/2+rate*((2*m+H).toNat:ℝ)/2+(1-rate)^(L*m-H).toNat/2 := by
  let A := (2*m+H).toNat
  let b := (L*m-H).toNat
  have hroute := shortTest_route ω hH ha hW hm hL hLM h x hx ht
  have htot := route_total_upper ω (alternatingRoute x) b (alternatingRoute_steps x)
    A hroute rule n hb
  have hdisc := route_discount_upper ω (alternatingRoute x) b (alternatingRoute_steps x)
    A hroute rule hr hr'
  rw [alternatingRoute_zero] at htot hdisc
  constructor
  · unfold Game.average
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    apply (div_le_iff₀ hn').mpr
    calc
      _ ≤ ((n:ℝ)+A)/2 := htot
      _ = (1/2+(A:ℝ)/(2*n))*n := by field_simp
  · exact hdisc

end
end FiniteRange.Games.Counterexample
