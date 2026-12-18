import FiniteRange.Games.ProportionalTail

/-! An exponential fixed-site tail for an arbitrary finite functional
passes to proportional-box uniform almost-sure convergence. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

theorem uniform_functional_ae_from_exp (F : ℕ → Site d → Ω → ℝ) (v : ℝ)
    (htail : ∀ (ε : ℝ), 0<ε → ∃ c C : ℝ, 0<c∧0<C∧
      ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |F n x ω-v|}≤C*Real.exp (-c*n)) :
    ∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
      dist (embed x) 0≤D*n → |F n x ω-v|≤ε := by
  classical
  have hgood (D k : ℕ) : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
      dist (embed x) 0≤D*n → |F n x ω-v|≤1/(k+1:ℕ) := by
    let ε : ℝ := 1/((k+1:ℕ):ℝ)
    have hε : 0<ε := by dsimp [ε]; positivity
    obtain ⟨c,C,hc,hC,ht⟩ := htail ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    let E (n : ℕ) := {ω | ∃ x : Site d, dist (embed x) 0≤D*n ∧
      ε< |F n x ω-v|}
    have hB (n : ℕ) (hn : n≥max N 1) : μ.real (E n)≤C*((2*D*n+1:ℕ):ℝ)^d*Real.exp (-c*n) := by
      let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
      let E' (x : S) := {ω | ε< |F n x ω-v|}
      have hs : E n ⊆ ⋃ x : S,E' x := by
        rintro ω ⟨x,hx,hh⟩
        exact Set.mem_iUnion.mpr ⟨⟨x,(latticeBall_finite (0:Site d) (D*n)).mem_toFinset.mpr (by simpa [embed_zero] using hx)⟩,hh⟩
      have hcard : (S.card:ℝ)≤((2*D*n+1:ℕ):ℝ)^d := by
        have h := latticeBall_card_bound (0:Site d) D n
        change S.card≤_ at h
        exact_mod_cast h
      calc
        _ ≤ μ.real (⋃ x : S,E' x) := measureReal_mono hs (measure_ne_top _ _)
        _ ≤ ∑ x : S, μ.real (E' x) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _x : S, C*Real.exp (-c*n) := Finset.sum_le_sum (fun x _ => hN n ((le_max_left _ _).trans hn) x)
        _ = (S.card:ℝ)*C*Real.exp (-c*n) := by simp; ring
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hC.le) (Real.exp_pos (-c*n)).le
          exact h.trans_eq (by ring)
    obtain ⟨K,hK,habsorb⟩ := polynomial_exp_absorb d hc D
    have hE : ∀ᶠ n in atTop, μ.real (E n)≤C*K*Real.exp (-c*n/2) := by
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have h₁ := hB n hn
      have h₂ := habsorb n (by omega)
      exact h₁.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h₂ hC.le)
    have hs : Summable (fun n : ℕ => C*K*Real.exp (-c*n/2)) := by
      have hh := (summable_geometric_of_lt_one (Real.exp_pos (-c/2)).le
        (by rw [← Real.exp_zero,Real.exp_lt_exp]; linarith)).mul_left (C*K)
      have he (n : ℕ) : Real.exp (-c*n/2)=(Real.exp (-c/2))^n := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      simpa only [he] using hh
    have hsum : Summable (fun n => μ.real (E n)) := Summable.of_norm_bounded_eventually_nat hs
      (hE.mono fun n hn => by simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn)
    have hl : (∑' n, μ (E n))≠∞ := by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
    have ha := ae_eventually_notMem hl
    filter_upwards [ha] with ω hω
    obtain ⟨N',hN'⟩ := eventually_atTop.mp hω
    exact ⟨N',fun n hn x hx => le_of_not_gt (fun hh => hN' n hn ⟨x,hx,hh⟩)⟩
  have hall := ae_all_iff.mpr (fun D => ae_all_iff.mpr (hgood D))
  filter_upwards [hall] with ω hw D ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := hw D k
  refine ⟨N,fun n hn x hx => (hN n hn x hx).trans ?_⟩
  have hk' : (0:ℝ)<k+1 := by positivity
  have he : ((k+1:ℕ):ℝ)=(k:ℝ)+1 := by push_cast; rfl
  rw [he]
  apply (div_le_iff₀ hk').mpr
  have h := (div_lt_iff₀ hε).mp hk
  push_cast
  nlinarith

end
end FiniteRange.Games
