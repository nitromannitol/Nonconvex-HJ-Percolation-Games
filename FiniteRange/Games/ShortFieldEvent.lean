import FiniteRange.Games.ShortCalendar
import FiniteRange.Games.MeanComparison
import FiniteRange.Games.MoveLattice
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! L7: arbitrary fixed-site polynomial tails give uniform convergence
at fourth-root block horizons throughout all reachable linear-time
balls. Strong class one already supplies every required power. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}

theorem polynomial_box_ae (F : ℕ→Site d→Ω→ℝ) (v : ℝ)
    (htail : ∀ ε>0, ∀ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |F n x ω-v|}≤1/(n:ℝ)^P) :
    ∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
      dist (embed x) 0≤D*(n+1:ℕ)^4 → |F n x ω-v|≤ε := by
  classical
  have hgood (D j : ℕ) : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
      dist (embed x) 0≤D*(n+1:ℕ)^4 → |F n x ω-v|≤1/((j+1:ℕ):ℝ) := by
    let ε : ℝ := 1/((j+1:ℕ):ℝ)
    have hε : 0<ε := by dsimp [ε]; positivity
    let E (n : ℕ) := {ω | ∃ x : Site d, dist (embed x) 0≤D*(n+1:ℕ)^4 ∧ ε< |F n x ω-v|}
    let C : ℝ := ((32*D+1:ℕ):ℝ)^d
    have ht : ∀ᶠ n in atTop, μ.real (E n)≤C*(1/(n:ℝ)^2) := by
      filter_upwards [htail ε hε (4*d+2),eventually_gt_atTop 0] with n hn hp
      let m : ℕ := (n+1)^4
      let S := (latticeBall_finite (0:Site d) ((D:ℝ)*m)).toFinset
      let E' (x : S) := {ω | ε< |F n x ω-v|}
      have hsub : E n ⊆ ⋃ x : S,E' x := by
        rintro ω ⟨x,hx,hω⟩
        exact Set.mem_iUnion.mpr ⟨⟨x,(latticeBall_finite (0:Site d) ((D:ℝ)*m)).mem_toFinset.mpr (by simpa [embed_zero,m] using hx)⟩,hω⟩
      have hcard : S.card≤(2*D*m+1)^d := latticeBall_card_bound (0:Site d) D m
      have hcard' : (S.card:ℝ)≤C*(n:ℝ)^(4*d) := by
        have h : (1:ℝ)≤n := by exact_mod_cast hp
        have h₁ : ((n:ℝ)+1)^4≤(2*(n:ℝ))^4 := by gcongr; linarith
        have h₂ : (1:ℝ)≤(n:ℝ)^4 := one_le_pow₀ h
        have h₃ : (2*(D:ℝ)*((n:ℝ)+1)^4+1)≤((32:ℝ)*D+1)*(n:ℝ)^4 := by
          nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0≤2*(D:ℝ) by positivity)]
        have hc' : (S.card:ℝ)≤(2*(D:ℝ)*((n:ℝ)+1)^4+1)^d := by
          have hc'' : (S.card:ℝ)≤(2*(D:ℝ)*(m:ℝ)+1)^d := by exact_mod_cast hcard
          simpa [m] using hc''
        apply hc'.trans
        dsimp [C]
        push_cast
        rw [show (n:ℝ)^(4*d)=((n:ℝ)^4)^d from pow_mul _ _ _,← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h₃ d
      calc
        _≤ μ.real (⋃ x : S,E' x) := measureReal_mono hsub (measure_ne_top _ _)
        _≤ ∑ x : S, μ.real (E' x) := measureReal_iUnion_fintype_le _
        _≤ ∑ _x : S, 1/(n:ℝ)^(4*d+2) := Finset.sum_le_sum (fun x _ => hn x)
        _=(S.card:ℝ)*(1/(n:ℝ)^(4*d+2))  := by simp
        _≤C*(n:ℝ)^(4*d)*(1/(n:ℝ)^(4*d+2)) := mul_le_mul_of_nonneg_right hcard' (by positivity)
        _=_ := by rw [pow_add]; field_simp
    have hs : Summable (fun n : ℕ => C*(1/(n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left _
    have hsum : Summable (fun n => μ.real (E n)) := Summable.of_norm_bounded_eventually_nat hs (ht.mono fun n hn => by
      simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn)
    have hfinite : (∑' n, μ (E n))≠∞ := by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hfinite] with ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.mp hω
    exact ⟨N,fun n hn x hx => le_of_not_gt (fun hb => hN n hn ⟨x,hx,hb⟩)⟩
  filter_upwards [ae_all_iff.mpr (fun D => ae_all_iff.mpr (hgood D))] with ω hω D ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := hω D j
  refine ⟨N,fun n hn x hx => (hN n hn x hx).trans ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_lt_iff₀ hε).mp hj
  push_cast
  nlinarith

theorem short_field_event (F : ℕ→Site d→Ω→ℝ) (v : ℝ)
    (htail : ∀ ε>0, ∀ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |F n x ω-v|}≤1/(n:ℝ)^P) :
    ∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ T : ℕ, ∀ t≥T, ∀ x : Site d,
      dist (embed x) 0≤D*t → |F (shortBlockLength t) x ω-v|≤ε := by
  filter_upwards [polynomial_box_ae F v htail] with ω hω D ε hε
  obtain ⟨N,hN⟩ := hω D ε hε
  refine ⟨N^4,fun t ht x hx => ?_⟩
  have hn : N≤shortBlockLength t := by
    unfold shortBlockLength
    rw [Nat.le_sqrt',Nat.le_sqrt']
    rw [← pow_mul]
    exact ht.trans (Nat.le_succ _)
  have hdist : dist (embed x) 0≤D*(shortBlockLength t+1:ℕ)^4 := by
    apply hx.trans
    exact_mod_cast Nat.mul_le_mul_left D (by have h := (shortBlockLength_bounds t).2; omega : t≤(shortBlockLength t+1)^4)
  exact hN _ hn _ hdist

end
end FiniteRange.Games
