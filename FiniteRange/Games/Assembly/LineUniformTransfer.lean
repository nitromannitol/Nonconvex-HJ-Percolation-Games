import FiniteRange.Games.Assembly.LineCostContinuity
import FiniteRange.Games.Assembly.LineLevel

/-! L6. Extend uniform rational resolvent estimates to positive real
rates by continuity, approaching from below so the proportional
interval remains valid. Then transfer to actual normalized discounts
and horizons. -/
open Filter Topology Metric Set
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem Game.resolvent_normalized (G : Game ℤ I J) (rule : Rule) {δ : ℝ} (hδ : 0<δ) (x : ℤ) :
    δ*G.resolvent rule δ x=G.discountValue rule (δ/(1+δ)) x := by
  unfold Game.resolvent
  field_simp [hδ.ne']

theorem rational_line_to_real (G : Game ℤ I J) (rule : Rule)
    {M h : ℝ} (hM : 0≤M) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hconv : ∀ A≥0, ∀ ε>0, ∃ δ₀>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ₀ →
      ∀ x : ℤ, |(x:ℝ)|≤A/(θ:ℝ) → |(θ:ℝ)*G.resolvent rule θ x-h|≤ε) :
    ∀ A≥0, ∀ ε>0, ∃ δ₀>0, ∀ θ, 0<θ → θ<δ₀ →
      ∀ x : ℤ, |(x:ℝ)|≤A/θ → |θ*G.resolvent rule θ x-h|≤ε := by
  intro A hA ε he
  obtain ⟨δ₀,hδ₀,hq⟩ := hconv A hA (ε/2) (half_pos he)
  refine ⟨δ₀,hδ₀,fun θ hθ hθ' x hx => ?_⟩
  let f := fun r : ℝ => |r*G.resolvent rule r x-h|
  have hres := (G.resolvent_continuousOn rule hM hpay x).continuousAt (Ioi_mem_nhds hθ)
  have hf : ContinuousAt f θ := ((continuous_id.continuousAt.mul hres).sub continuousAt_const).abs
  by_contra! hb
  have hh : ∀ᶠ r in 𝓝 θ, ε/2 < f r := hf.eventually (lt_mem_nhds ((half_lt_self he).trans hb))
  obtain ⟨s,hs,hnear⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (max_lt hθ (sub_lt_self θ hs) : max 0 (θ-s)<θ)
  have hr0 : 0<(r:ℝ) := (le_max_left _ _).trans_lt hr
  have hd : dist (r:ℝ) θ<s := by
    rw [Real.dist_eq,abs_of_nonpos (by linarith only [hr'])]
    linarith only [(le_max_right _ _).trans_lt hr]
  have hx' := hx.trans (div_le_div_of_nonneg_left hA hr0 hr'.le)
  exact (not_le.mpr (hnear hd)) (hq r (by exact_mod_cast hr0) (hr'.trans hθ') x hx')

theorem line_real_transfer (G : Game ℤ I J) (rule : Rule)
    (hdist : ∀ x y : ℤ, dist x y=|((y-x:ℤ):ℝ)|)
    {D M h : ℝ} (hD : 0≤D) (hM : 0≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hconv : ∀ A≥0, ∀ ε>0, ∃ δ₀>0, ∀ θ, 0<θ → θ<δ₀ →
      ∀ x : ℤ, |(x:ℝ)|≤A/θ → |θ*G.resolvent rule θ x-h|≤ε) :
    (∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
      |(x:ℝ)|≤A*n → |G.average rule n x-h|≤ε) ∧
    (∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ x : ℤ,
      |(x:ℝ)|≤A*t → |G.discountValue rule (1/t) x-h|≤ε) := by
  have hd0 (x : ℤ) : dist x 0=|(x:ℝ)| := by rw [hdist,zero_sub,Int.cast_neg,abs_neg]
  constructor
  · intro A hA ε he
    obtain ⟨δ₀,hδ₀,hc⟩ := hconv (A+D) (add_nonneg hA hD) (ε/3) (by positivity)
    have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (gt_mem_nhds hδ₀)] with n hn hn' x hx
    have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
    have hθ : 0<1/(n:ℝ) := by positivity
    have hc' : ∀ y : ℤ, dist y x≤D*n →
        |G.discountValue rule ((1/(n:ℝ))/(1+1/(n:ℝ))) y-h|≤ε/3 := by
      intro y hy
      have hh := dist_triangle y x 0
      rw [hd0 y,hd0 x] at hh
      have hfit : |(y:ℝ)|≤(A+D)/(1/(n:ℝ)) := by
        have heq : (A+D)/(1/(n:ℝ))=(A+D)*n := by field_simp [hn0.ne']
        rw [heq]
        nlinarith only [hh,hy,hx]
      rw [← G.resolvent_normalized rule hθ]
      exact hc _ hθ hn' y hfit
    have hh := G.horizon_from_discount rule hD hM hmove hpay hn x hc'
    linarith only [hh]
  · intro A hA ε he
    obtain ⟨δ₀,hδ₀,hc⟩ := hconv (2*A) (by positivity) ε he
    filter_upwards [eventually_ge_atTop (max 2 (2+1/δ₀))] with t ht x hx
    have ht2 : 2≤t := (le_max_left _ _).trans ht
    have ht' : 2+1/δ₀≤t := (le_max_right _ _).trans ht
    have ht0 : 0<t := by linarith only [ht2]
    let θ := 1/(t-1)
    have hsub : 0 < t-1 := by linarith only [ht2]
    have hθ : 0<θ := div_pos one_pos hsub
    have hθ' : θ<δ₀ := by
      dsimp [θ]
      apply (div_lt_iff₀ (by linarith only [ht2] : 0<t-1)).mpr
      have hh := mul_le_mul_of_nonneg_right ht' hδ₀.le
      have heq : (2+1/δ₀)*δ₀=2*δ₀+1 := by field_simp
      rw [heq] at hh
      nlinarith only [hh,hδ₀]
    have hfit : |(x:ℝ)|≤2*A/θ := by
      have heq : 2*A/θ=2*A*(t-1) := by dsimp [θ]; field_simp
      rw [heq]
      nlinarith only [hx,mul_le_mul_of_nonneg_left ht2 hA]
    have hr : θ/(1+θ)=1/t := by dsimp [θ]; field_simp [ht0.ne',hsub.ne']; ring
    rw [← hr,← G.resolvent_normalized rule hθ]
    exact hc θ hθ hθ' x hfit

end
end FiniteRange.Games
