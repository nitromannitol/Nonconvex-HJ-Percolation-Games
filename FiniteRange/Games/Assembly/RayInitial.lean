import FiniteRange.Games.Assembly.BallTransfer

/-! Choose the short age after the slope gap. Uniformity on compact
tilts removes the short-test exception at this fixed aperture. -/
open MeasureTheory Filter Set Metric
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem short_test (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {Q : Set E} (hQ : IsCompact Q) {c τ ε C : ℝ}
    (hc : ∀ q ∈ Q, m.level pos r q < c) (ht : 0 < τ) (he : 0 < ε) (hC : 0 < C) :
    ∀ᶠ T : ℕ in atTop, 0 < ⌊τ*T⌋₊ ∧
      μ.real (m.shortFailure pos Q ⌊τ*T⌋₊ (C*T) c) < ε := by
  let A := 1+2*C/τ
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hT : Tendsto (fun T : ℕ => τ*T) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos ht).mpr tendsto_natCast_atTop_atTop
  have hf := tendsto_nat_floor_atTop.comp hT
  have hsm := (m.compact_above pos hdist h hA hQ hc).vanish tendsto_natCast_atTop_atTop he
  filter_upwards [hf.eventually (eventually_gt_atTop 0),hf.eventually hsm] with T h₁ h₂
  let k := ⌊τ*T⌋₊
  have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from h₁)
  have hr : C*T ≤ A*k := by
    have hl : τ*T < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold A
    field_simp
    linarith only [mul_lt_mul_of_pos_left hl hC,mul_le_mul_of_nonneg_left hk hC.le,
      show 0 ≤ τ*(k:ℝ) by positivity]
  refine ⟨h₁,lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top μ _)) h₂⟩
  exact fun _ ⟨x,hx,hq⟩ => ⟨x,hx.trans hr,hq⟩

theorem ray_initial [FiniteDimensional ℝ E] (pos : X →+ E)
    (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {r : TailKind} {M : ℝ} (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (p e : E) (he : ‖e‖ = 1) {K : ℕ} (hK : 1 ≤ K)
    {b δ g c a β π₀ w ε : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hδ : 0 < δ) (hδ' : δ < 1/4) (hw : 0 < w) (hw' : w ≤ 1)
    (hc : a-g/4 < c) (hg : 0 < g) (hβ : 0 < β)
    (hQ : ∀ q ∈ closedBall (p+b • e) (b-b*δ), m.level pos r q < c-β)
    (hcost : δ*(m.D^2+2*(4*m.D*K)*(4*(4*m.D*K)+1)) ≤ (w/4)^2)
    (hloss : b*δ*(4*(4*m.D*K)+3*m.D+1) ≤ g/2)
    (hε : 0 < ε) (hcount : rayCost m.D w d * (K:ℝ)^d * (1-π₀)^K ≤ ε)
    (hlow : ∃ᶠ T : ℕ in atTop, μ.real (m.hit (projectedPotential pos p)
      T (w*T) (Ici (a-g)) 0) ≤ 1-π₀) :
    ∃ᶠ s in atTop, m.contactProb (projectedPotential pos p)
      (projectedPotential pos (p+(b*δ) • e)) (b*δ) c s 0 ≤ 2*ε := by
  obtain ⟨τ,hτ,hτδ,hgap⟩ := ray_time_exists hβ hδ hb m.pos
  have hD := m.pos
  have hk : 0 < K := hK
  have hs := m.short_test pos hdist hpay (isCompact_closedBall _ _) hQ hτ hε
    (by positivity : 0 < 2*(5*m.D*K))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨T,hlo,⟨hh,hbad⟩,hN,hT⟩ := (hlow.and_eventually
    (hs.and ((eventually_ge_atTop N).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop m.ρ))))).exists
  have ht := m.range_nonneg.trans_lt hT
  have hfl := Nat.floor_le (mul_pos hτ ht).le
  have hg' := hgap _ _ ht (by exact_mod_cast hh) hfl
  have hu := hfl.trans (mul_le_mul_of_nonneg_right hτδ.le ht.le)
  have hinit := m.ray_initial_bound pos hdist p e he hK hT hh hb hb' hδ hδ' hw hw'
    hc hg hu hg' hcost hloss hlo
  rw [mul_assoc (2:ℝ) (5*m.D*K)] at hbad
  exact ⟨5*K*T,hN.trans (Nat.le_mul_of_pos_left _ (by positivity)),hinit.trans
    (by linarith only [hbad,hcount])⟩

end
end FiniteRange.Games.TranslateModel
