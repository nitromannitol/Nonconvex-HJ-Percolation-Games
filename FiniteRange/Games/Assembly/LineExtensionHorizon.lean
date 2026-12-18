import FiniteRange.Games.Assembly.LineExtensionCost
import FiniteRange.Games.Assembly.LineHorizonCanonical

/-! L5. Transfer eventual all-site horizon cost and finite lower
centered means from an extension to the field law, using the exact
integer-age reciprocal family and the canonical weak-means theorem. -/
open Filter MeasureTheory
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω Ω' I J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [IsProbabilityMeasure ν] in
theorem line_horizon_positive_means_on_field_law (π : Ω→Ω') (hπ : MeasurePreserving π μ ν)
    (q : I→J→ℤ) (g : Ω'→PayoffField ℤ I J) (rule : Rule) (m : ℤ)
    (hg : Measurable g) {M : ℝ} (hM : 0≤M) (hpay : ∀ᵐ ω ∂ν, ∀ x i j, |g ω x i j|≤M)
    (K : Ω→ℤ→ℝ) (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hmean : ∀ᵐ ω ∂μ, ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
      (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), K ω x)≤B*((R:ℝ)+1))
    (hcost : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n≥N, ∀ x,
      (latticeGame q (g (π ω))).total rule n x-
        (latticeGame q (g (π ω))).total rule n (x+m)≤K ω x) :
    0<ν {ω | ∃ N : ℕ, ∃ K : ℤ→ℝ,
      (∀ x, 0≤K x) ∧ (∀ n≥N, ∀ x, (latticeGame q (g ω)).total rule n x-
        (latticeGame q (g ω)).total rule n (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ x∈Finset.Icc (-(R:ℤ)) (R:ℤ), K x)≤B*((R:ℝ)+1)} := by
  let F₀ := fun n ω => (latticeGame q (g ω)).total rule n
  let F := lineAgeFamily F₀
  have hmes : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) ν :=
    fun θ _ x => ((measurable_evaluation (fun x i j => x+q i j) g hg rule 1 1 (lineAge θ) x).div_const _).aemeasurable
  have hbound : ∀ᵐ ω ∂ν, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M := by
    filter_upwards [hpay] with ω hw θ hθ x
    change |(θ:ℝ)*lineAgeFamily F₀ θ ω x|≤_
    have hn : 0<(lineAge θ:ℝ) := by exact_mod_cast lineAge_pos hθ
    rw [lineAgeFamily_normalized F₀ hθ,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact (latticeGame q (g ω)).total_bound rule hw _ _
  have hweak : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, F θ (π ω) x-F θ (π ω) (x+m)≤K ω x := by
    filter_upwards [hcost,hK] with ω hw hK
    obtain ⟨N,hN⟩ := hw
    refine ⟨1/((N:ℝ)+1),by positivity,fun θ hθ hθ' x => ?_⟩
    have hr : 0<(θ:ℝ) := by exact_mod_cast hθ
    have hh := (lt_div_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp hθ'
    have hh' : (N:ℝ)+1<1/(θ:ℝ) := (lt_div_iff₀ hr).mpr (by linarith only [hh])
    have hceil : 1/(θ:ℝ)≤(lineAge θ:ℝ) := Nat.le_ceil _
    have hN' : N≤lineAge θ := by exact_mod_cast (show (N:ℝ)≤(lineAge θ:ℝ) by linarith only [hh',hceil])
    exact lineAgeFamily_cost F₀ hθ (π ω) x (x+m) (hK x) (hN _ hN' x)
  apply (line_positive_means_on_field_law π hπ F m hM hmes hbound K hK hmean hweak).trans_le
  apply measure_mono
  rintro ω ⟨δ,hδ,K',hK',hcost,hmean⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 (1/δ))
  refine ⟨N,K',hK',?_,hmean⟩
  intro n hn x
  have hn1 : (1:ℝ)<n := ((le_max_left _ _).trans_lt hN).trans_le (by exact_mod_cast hn)
  have hn0 : 0<n := by exact_mod_cast (zero_lt_one.trans hn1)
  let θ : ℚ := 1/(n:ℚ)
  have hθ : 0<θ := by dsimp [θ]; positivity
  have hθ' : (θ:ℝ)<δ := by
    dsimp [θ]
    push_cast
    apply (div_lt_iff₀ (show 0<(n:ℝ) by exact_mod_cast hn0)).mpr
    have hh := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hN)
    have hh' := mul_le_mul_of_nonneg_right (show (N:ℝ)≤n by exact_mod_cast hn) hδ.le
    linarith only [hh,hh']
  have he : lineAge θ=n := lineAge_reciprocal n hn0
  have hs : lineAgeScale θ=1 := by
    unfold lineAgeScale
    rw [he]
    dsimp [θ]
    push_cast
    field_simp [show (n:ℝ)≠0 by exact_mod_cast hn0.ne']
  have hh := hcost θ hθ hθ' x
  change lineAgeFamily F₀ θ ω x-lineAgeFamily F₀ θ ω (x+m)≤_ at hh
  unfold lineAgeFamily at hh
  rwa [he,hs,div_one,div_one] at hh

end
end FiniteRange.Games
