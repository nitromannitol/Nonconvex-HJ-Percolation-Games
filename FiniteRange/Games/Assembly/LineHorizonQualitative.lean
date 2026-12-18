import FiniteRange.Games.Assembly.LineHorizonNoGap
import FiniteRange.Games.Assembly.LineQualitative
import FiniteRange.Games.BlockLimit

/-! L5–L6. Apply the deterministic threshold selection to horizon
totals and then the actual finite-block discount comparison. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem stationary_line_horizon_qualitative
    (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) (hU : Ergodic U μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule) (K : Ω→ℤ→ℝ)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    {M : ℝ} (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m))
    (hUneg : ∀ n : ℕ, U.symm^[n]=shift (-((n:ℤ)*m)))
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j)
    (hstatK : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k))
    (hKi : ∀ x, Integrable (fun ω => K ω x) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hcost : ∀ᵐ ω ∂μ, ∀ n x, (latticeGame q (g ω)).total rule n x≤
      (latticeGame q (g ω)).total rule n (x+m)+K ω x) :
    ∃ h : ℝ, |h|≤M ∧ ∀ᵐ ω ∂μ,
      (∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*n → |(latticeGame q (g ω)).average rule n x-h|≤ε) ∧
      (∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ x : ℤ,
        |(x:ℝ)|≤A*t → |(latticeGame q (g ω)).discountValue rule (1/t) x-h|≤ε) := by
  let F₀ := fun n ω => (latticeGame q (g ω)).total rule n
  let F := lineAgeFamily F₀
  have hTerg := line_unit_ergodic T U hT hU shift hm hpos hUpos
  obtain ⟨hmeas,hstat₀,hbound₀⟩ := lattice_total_laws q g rule shift hg hpay hstatG
  obtain ⟨hmes,hstat,hbound⟩ := lineAgeFamily_laws F₀ shift hM hmeas hstat₀ hbound₀
  have hstat1 : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, F θ (T ω) x=F θ ω (x+1) := by
    filter_upwards [hstat] with ω hw θ hθ x
    have hh := hw θ hθ 1 x
    have he : shift 1=(T:Ω→Ω) := by simpa only [Nat.cast_one,Function.iterate_one] using hpos 1
    rwa [he] at hh
  have hno : ∀ l u : ℝ, l<u →
      (∀ᵐ ω ∂μ, LineFrequentLow F l ω) →
      (∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω x => -F θ ω x) (-u) ω) → False := by
    intro l u hlu hlo hhi
    let a := (l+u)/2
    let η := (u-l)/12
    have hη : 0<η := by dsimp [η]; positivity
    have hl : l<a-5*η := by dsimp [a,η]; linarith only [hlu]
    have hr : -u< -a-5*η := by dsimp [a,η]; linarith only [hlu]
    have hlo' : ∀ᵐ ω ∂μ, LineFrequentLow F (a-5*η) ω := by
      filter_upwards [hlo] with ω hw
      obtain ⟨C,hC⟩ := hw
      refine ⟨C,fun N => ?_⟩
      obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
      exact ⟨θ,x,hθ,hθ',hx,hval.trans hl⟩
    have hhi' : ∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω x => -F θ ω x) (-a-5*η) ω := by
      filter_upwards [hhi] with ω hw
      obtain ⟨C,hC⟩ := hw
      refine ⟨C,fun N => ?_⟩
      obtain ⟨θ,x,hθ,hθ',hx,hval⟩ := hC N
      exact ⟨θ,x,hθ,hθ',hx,hval.trans hr⟩
    exact stationary_line_horizon_no_gap T U hT hU shift hpos hneg hX6 q g rule K
      hη hM hm hUpos hUneg hD hmove hg hpay hstatG hstatK hKi hK hcost hlo' hhi'
  obtain ⟨h,hh,hconv⟩ := line_deterministic_level T hTerg 1 F hM hmes hstat1 hbound hno
  refine ⟨h,hh,?_⟩
  filter_upwards [hconv,hpay] with ω hw hpay
  let G := latticeGame q (g ω)
  have hdist0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
  have hhoriz : ∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
      |(x:ℝ)|≤A*n → |G.average rule n x-h|≤ε := by
    intro A hA ε he
    obtain ⟨δ,hδ,hc⟩ := hw A hA ε he
    have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds hδ)] with n hn hn' x hx
    let θ : ℚ := 1/(n:ℚ)
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hθ : 0<θ := by dsimp [θ]; positivity
    have hθeq : (θ:ℝ)=1/(n:ℝ) := by simp [θ]
    have hfit : |(x:ℝ)|≤A/(θ:ℝ) := by rw [hθeq,show A/(1/(n:ℝ))=A*n by field_simp [hn0.ne']]; exact hx
    have hh := hc θ hθ (by rwa [hθeq]) x hfit
    change |(θ:ℝ)*lineAgeFamily F₀ θ ω x-h|≤ε at hh
    rw [lineAgeFamily_normalized F₀ hθ,show lineAge θ=n from lineAge_reciprocal n hn] at hh
    exact hh
  have hstep : ∀ x i j, dist (G.next x i j) x≤(D:ℝ) := by
    intro x i j
    change dist (x+q i j) x≤_
    rw [hdist,show x-(x+q i j)= -(q i j) by abel,Int.cast_neg,abs_neg]
    exact hmove i j
  refine ⟨hhoriz,?_⟩
  intro A hA ε he
  have hH : ∀ B≥0, ∀ e>0, ∃ N : ℕ, ∀ n≥N, ∀ x : ℤ,
      dist x 0≤B*n → |G.average rule n x-h|≤e := by
    intro B hB e he'
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hhoriz B hB e he')
    exact ⟨N,fun n hn x hx => hN n hn x (by rwa [hdist0] at hx)⟩
  obtain ⟨r,hr,hR⟩ := G.discount_from_proportional_horizons rule hM hpay hstep 0 h hH A hA ε he
  filter_upwards [eventually_ge_atTop (max 1 (1/r))] with t ht x hx
  have ht1 : 1≤t := (le_max_left _ _).trans ht
  have ht0 : 0<t := zero_lt_one.trans_le ht1
  have h₁ : 1/t≤1 := (div_le_iff₀ ht0).mpr (by linarith only [ht1])
  have h₂ : 1/t≤r := by
    apply (div_le_iff₀ ht0).mpr
    have hh := (div_le_iff₀ hr).mp ((le_max_right _ _).trans ht)
    linarith only [hh]
  have hfit : dist x 0≤A/(1/t) := by
    rw [hdist0,show A/(1/t)=A*t by field_simp [ht0.ne']]
    exact hx
  exact hR _ (by positivity) h₁ h₂ x hfit

end
end FiniteRange.Games
