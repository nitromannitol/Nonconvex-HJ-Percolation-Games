import FiniteRange.Games.MeanComparison
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import FiniteRange.Games.MoveLattice

/-! O3: exponential fixed-site finite horizon deviations survive the
polynomial union over all starts in a proportional ball, and are summable
in the horizon. The full event works for every integer box factor. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {d : ℕ}

theorem polynomial_exp_absorb (d : ℕ) {c : ℝ} (hc : 0<c) (D : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n → ((2*D*n+1:ℕ):ℝ)^d*Real.exp (-c*n)≤C*Real.exp (-c*n/2) := by
  let r := Real.exp (-c/2)
  have hr : ‖r‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]; rw [← Real.exp_zero,Real.exp_lt_exp]; linarith
  have hs := summable_pow_mul_geometric_of_norm_lt_one d hr
  let K := ∑' n : ℕ, (n:ℝ)^d*r^n
  have hK : 0≤K := tsum_nonneg (fun n => by dsimp [r]; positivity)
  let C := ((2*D+1:ℕ):ℝ)^d*(K+1)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro n hn
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hcard : ((2*D*n+1:ℕ):ℝ)^d≤((2*D+1:ℕ):ℝ)^d*(n:ℝ)^d := by
    rw [← mul_pow]
    push_cast
    gcongr
    nlinarith
  have hkn : (n:ℝ)^d*r^n≤K := by
    have h := hs.sum_le_tsum {n} (fun i _ => by dsimp [r]; positivity)
    simpa [K] using h
  have he : r^n=Real.exp (-c*n/2) := by dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    _ ≤ (((2*D+1:ℕ):ℝ)^d*(n:ℝ)^d)*Real.exp (-c*n) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = ((2*D+1:ℕ):ℝ)^d*((n:ℝ)^d*r^n)*Real.exp (-c*n/2) := by
      rw [show Real.exp (-c*n)=r^n*Real.exp (-c*n/2) by rw [he,← Real.exp_add]; congr 1; ring]
      ring
    _ ≤ C*Real.exp (-c*n/2) := by dsimp [C]; gcongr; linarith

/-- A fixed tolerance exponential bound propagates to all starts in
an actual proportional Euclidean ball. -/
theorem proportional_horizon_tail (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (p : Space d) (rule : Rule) (v : ℝ) (D : ℕ) {ε c C : ℝ} (hc : 0<c) (hC : 0<C)
    (htail : ∀ n : ℕ, 0<n → ∀ x : Site d,
      μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-v|}≤C*Real.exp (-c*n)) :
    ∃ C' : ℝ, 0<C' ∧ ∀ n : ℕ, 0<n →
      μ.real {ω | ∃ x : Site d, dist (embed x) 0≤D*n ∧
        ε< |(sampleGame q g ω p).average rule n x-v|}≤C'*Real.exp (-c*n/2) := by
  classical
  obtain ⟨K,hK,habsorb⟩ := polynomial_exp_absorb d hc D
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro n hn
  let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
  let E (x : S) := {ω | ε< |(sampleGame q g ω p).average rule n x-v|}
  have hs : {ω | ∃ x : Site d, dist (embed x) 0≤D*n ∧
      ε< |(sampleGame q g ω p).average rule n x-v|} ⊆ ⋃ x : S,E x := by
    rintro ω ⟨x,hx,hh⟩
    refine Set.mem_iUnion.mpr ⟨⟨x,?_⟩,hh⟩
    exact (latticeBall_finite (0:Site d) (D*n)).mem_toFinset.mpr (by simpa [embed_zero] using hx)
  have hcard : S.card≤(2*D*n+1)^d := latticeBall_card_bound _ _ _
  calc
    _ ≤ μ.real (⋃ x : S,E x) := measureReal_mono hs (measure_ne_top _ _)
    _ ≤ ∑ x : S, μ.real (E x) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ x : S, C*Real.exp (-c*n) := Finset.sum_le_sum (fun x _ => htail n hn x)
    _ = (S.card:ℝ)*C*Real.exp (-c*n) := by simp; ring
    _ ≤ C*((2*D*n+1:ℕ):ℝ)^d*Real.exp (-c*n) := by
      have hh : (S.card:ℝ)≤((2*D*n+1:ℕ):ℝ)^d := by exact_mod_cast hcard
      calc
        _ ≤ (((2*D*n+1:ℕ):ℝ)^d)*C*Real.exp (-c*n) := by gcongr
        _ = _ := by ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (habsorb n hn) hC.le

/-- The same estimate holds eventually in n, which suffices for
Borel-Cantelli and proportional-ball uniform almost-sure convergence. -/
theorem uniform_horizon_ae_from_exp (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (p : Space d) (rule : Rule) (v : ℝ)
    (htail : ∀ (ε : ℝ), 0<ε → ∃ c C : ℝ, 0<c∧0<C∧
      ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-v|}≤C*Real.exp (-c*n)) :
    ∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
      dist (embed x) 0≤D*n → |(sampleGame q g ω p).average rule n x-v|≤ε := by
  classical
  have hgood (D k : ℕ) : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
      dist (embed x) 0≤D*n → |(sampleGame q g ω p).average rule n x-v|≤1/(k+1:ℕ) := by
    let ε : ℝ := 1/((k+1:ℕ):ℝ)
    have hε : 0<ε := by dsimp [ε]; positivity
    obtain ⟨c,C,hc,hC,ht⟩ := htail ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ht
    let E (n : ℕ) := {ω | ∃ x : Site d, dist (embed x) 0≤D*n ∧
      ε< |(sampleGame q g ω p).average rule n x-v|}
    have hB (n : ℕ) (hn : n≥max N 1) : μ.real (E n)≤C*((2*D*n+1:ℕ):ℝ)^d*Real.exp (-c*n) := by
      let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
      let E' (x : S) := {ω | ε< |(sampleGame q g ω p).average rule n x-v|}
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
