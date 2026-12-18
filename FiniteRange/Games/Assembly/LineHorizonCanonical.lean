import FiniteRange.Games.Assembly.LineCanonicalCost
import FiniteRange.Games.Assembly.LineHorizonQualitative

/-! L5 variant. Eventual one-sided horizon comparisons with finite lower
centered means on a positive-probability set yield a canonical integrable
all-age cost, hence the actual horizon and discount limits. -/
open Filter MeasureTheory
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem stationary_line_horizon_qualitative_from_positive_means
    (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) (hU : Ergodic U μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (hpres : ∀ k, MeasurePreserving (shift k) μ μ)
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    {M : ℝ} (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m))
    (hUneg : ∀ n : ℕ, U.symm^[n]=shift (-((n:ℤ)*m)))
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j)
    (hweak : 0<μ {ω | ∃ N : ℕ, ∃ K : ℤ→ℝ,
      (∀ x, 0≤K x) ∧
      (∀ n≥N, ∀ x, (latticeGame q (g ω)).total rule n x-
          (latticeGame q (g ω)).total rule n (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), K k)≤B*((R:ℝ)+1)}) :
    ∃ h : ℝ, |h|≤M ∧ ∀ᵐ ω ∂μ,
      (∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*n → |(latticeGame q (g ω)).average rule n x-h|≤ε) ∧
      (∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*t → |(latticeGame q (g ω)).discountValue rule (1/t) x-h|≤ε) := by
  let F₀ := fun n ω => (latticeGame q (g ω)).total rule n
  let F := lineAgeFamily F₀
  let K := fun ω x => (lineCanonicalCost F m ω x).toReal+2*M
  have hTerg := line_unit_ergodic T U hT hU shift hm hpos hUpos
  obtain ⟨hmeas,hstat₀,hbound₀⟩ := lattice_total_laws q g rule shift hg hpay hstatG
  obtain ⟨hmes,hstat,hbound⟩ := lineAgeFamily_laws F₀ shift hM hmeas hstat₀ hbound₀
  have hweak' : 0<μ {ω | ∃ δ>0, ∃ K : ℤ→ℝ,
      (∀ x, 0≤K x) ∧
      (∀ θ : ℚ, 0<θ → (θ:ℝ)<δ → ∀ x, F θ ω x-F θ ω (x+m)≤K x) ∧
      ∃ B≥(0:ℝ), ∃ᶠ R : ℕ in atTop,
        (∑ k∈Finset.Icc (-(R:ℤ)) (R:ℤ), K k)≤B*((R:ℝ)+1)} := by
    apply hweak.trans_le
    apply measure_mono
    rintro ω ⟨N,B,hB,hcost,hmean⟩
    refine ⟨1/((N:ℝ)+1),by positivity,B,hB,?_,hmean⟩
    intro θ hθ hθ' x
    have hr : 0<(θ:ℝ) := by exact_mod_cast hθ
    have hh := (lt_div_iff₀ (show 0<(N:ℝ)+1 by positivity)).mp hθ'
    have hh' : (N:ℝ)+1<1/(θ:ℝ) := (lt_div_iff₀ hr).mpr (by linarith only [hh])
    have hceil : 1/(θ:ℝ)≤(lineAge θ:ℝ) := Nat.le_ceil _
    have hN : N≤lineAge θ := by exact_mod_cast (show (N:ℝ)≤(lineAge θ:ℝ) by linarith only [hh',hceil])
    exact lineAgeFamily_cost F₀ hθ ω x (x+m) (hB x) (hcost _ hN x)
  obtain ⟨hKi,hcost,hstatK⟩ := lineCanonicalCost_integrable T hTerg hX6 shift
    (fun n => (hpos n).symm) hpres F m hM hmes hstat hbound hweak'
  have hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x :=
    Eventually.of_forall fun ω x => add_nonneg ENNReal.toReal_nonneg (by positivity)
  have hKS : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k) := by
    filter_upwards [hstatK] with ω hw k x
    dsimp [K]
    rw [hw]
  have hcost' : ∀ᵐ ω ∂μ, ∀ n x, F₀ n ω x≤F₀ n ω (x+m)+K ω x := by
    filter_upwards [hcost,hbound₀] with ω hw hpay n x
    by_cases hn : n≤1
    · have hh := (abs_le.mp (hpay n x)).2
      have hh' := (abs_le.mp (hpay n (x+m))).1
      have hn' : (n:ℝ)≤1 := by exact_mod_cast hn
      have hMn := mul_le_mul_of_nonneg_left hn' hM
      dsimp [K]
      linarith only [hh,hh',hMn,(show 0≤(lineCanonicalCost F m ω x).toReal from ENNReal.toReal_nonneg)]
    have hn' : 0<n := by omega
    let θ : ℚ := 1/(n:ℚ)
    have hθ : 0<θ := by dsimp [θ]; positivity
    have hθ' : θ<1 := by
      dsimp [θ]
      apply (div_lt_iff₀ (show 0<(n:ℚ) by exact_mod_cast hn')).mpr
      simpa using (show (1:ℚ)<n by exact_mod_cast (show 1<n by omega))
    have he : lineAge θ=n := lineAge_reciprocal n hn'
    have hs : lineAgeScale θ=1 := by
      unfold lineAgeScale
      rw [he]
      dsimp [θ]
      push_cast
      field_simp [show (n:ℝ)≠0 by exact_mod_cast hn'.ne']
    have hc := (hw x).2 θ hθ hθ'
    change lineAgeFamily F₀ θ ω x-lineAgeFamily F₀ θ ω (x+m)≤_ at hc
    unfold lineAgeFamily at hc
    rw [he,hs,div_one,div_one] at hc
    dsimp [K]
    linarith only [hc,hM]
  exact stationary_line_horizon_qualitative T U hT hU shift hpos hneg hX6 q g rule K hdist hM hm
    hUpos hUneg hD hmove hg hpay hstatG hKS (fun x => (hKi x).add (integrable_const _)) hK hcost'

end
end FiniteRange.Games
