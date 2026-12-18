import FiniteRange.Games.Assembly.DyadicDecay

/-! H9. Allow exponentially many translates at each dyadic scale.
The choice of weak exponent can be made after the input estimates. -/
open Filter MeasureTheory Real Set
namespace FiniteRange.Games.TailKind
open FiniteRange.Shared
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem countable_cost {E : ℕ → Set Ω} {a : ℝ}
    (h : ∀ k : ℕ, μ.real (E k) ≤ indexCost k * a) :
    μ.real (⋃ k, E k) ≤ (∑' k, indexCost k) * a := by
  have hs := indexCost_sum.mul_right a
  have hh := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) h hs
  rw [← tsum_mul_right]
  refine le_trans ?_ (hh.tsum_le_tsum h hs)
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ => measureReal_nonneg)).mp
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hh]
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact measure_iUnion_le _

theorem slab_union {r : TailKind} {γ ν : ℝ} (hg : r.accepts γ)
    (hu : ν < 1) (hv : ν ≤ γ ∨ r ≠ .weak)
    {f : ℕ → ℝ} (hf : Rapid atTop (fun n : ℕ => weight γ n) f)
    {E : ℕ → ℕ → Set Ω} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hp : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      μ.real (E N k) ≤ C*exp (B*r.length ν N)*f (r.slab ν N k)) :
    r.small atTop Nat.cast (fun N : ℕ => μ.real (⋃ k, E N k)) := by
  let D := (∑' k, indexCost k)*C
  have hd : 0 ≤ D := mul_nonneg (tsum_nonneg fun k => by unfold indexCost; positivity) hC
  refine ⟨γ,hg,?_⟩
  intro A hA
  filter_upwards [hp,length_cost hg hv,slab_decay (r:=r) (nonneg hg) hu hf
      (show 0 < A+D+B by positivity),
    (weight_top tendsto_natCast_atTop_atTop (nonneg hg)).eventually (eventually_ge_atTop 1)]
    with N hn hl hf' hw
  refine (countable_cost (a:=C*exp (-(A+D)*weight γ N))
    (E:=E N) ?_).trans ?_
  · intro k
    refine (hn k).trans ((mul_le_mul_of_nonneg_left (hf' k) (by positivity)).trans ?_)
    rw [show C*exp (B*r.length ν N)*(indexCost k*exp (-(A+D+B)*weight γ N)) =
      indexCost k*(C*(exp (B*r.length ν N)*exp (-(A+D+B)*weight γ N))) by ring,
      ← exp_add]
    have hk : 0 ≤ indexCost k := by unfold indexCost; positivity
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left hl hB])) hC) hk
  · rw [← mul_assoc]
    exact absorb_count hw hd A

end
end FiniteRange.Games.TailKind
