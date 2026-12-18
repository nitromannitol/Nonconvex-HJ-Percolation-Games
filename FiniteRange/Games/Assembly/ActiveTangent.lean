import FiniteRange.Games.Assembly.RayInitial
import FiniteRange.Games.Assembly.RecordDecay
import FiniteRange.Shared.Tangent

/-! H3–H6. A slope with a tangent ball cannot have a persistent
downward gap on a smaller proportional ball. -/
open MeasureTheory Filter Set Metric
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem level_continuous (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (r : TailKind) : Continuous (m.level pos r) := by
  suffices LipschitzWith ⟨m.D,m.pos.le⟩ (m.level pos r) from this.continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq,abs_le]
  have h₁ := m.level_lip pos hdist h r p q
  have h₂ := m.level_lip pos hdist h r q p
  rw [dist_comm q p] at h₂
  change - (m.D*dist p q) ≤ _ ∧ _ ≤ m.D*dist p q
  constructor <;> linarith only [h₁,h₂]

variable [FiniteDimensional ℝ E]

private theorem tangent_window {U : E → ℝ} (hu : Continuous U)
    {p e : E} {b δ g : ℝ} (he : ‖e‖ = 1) (hb : 0 < b)
    (hδ : 0 < δ) (hd : δ < 1/4) (hg : 0 < g)
    (ht : ∀ q ∈ ball (p+b • e) b, U q < U p) :
    ∃ c β : ℝ, U p-g/4 < c ∧ c < U p ∧ 0 < β ∧ U (p+(b*δ) • e) < c ∧
      ∀ q ∈ closedBall (p+b • e) (b-b*δ), U q < c-β := by
  have hlt : b*δ < b := mul_lt_of_lt_one_right hb (by linarith only [hd])
  have hq : p+(b*δ) • e ∈ closedBall (p+b • e) (b-b*δ) := by
    rw [mem_closedBall,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hlt.le),he]
    linarith
  obtain ⟨q,hqm,hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨_,hq⟩ hu.continuousOn
  have hm' := ht q (closedBall_subset_ball (sub_lt_self b (mul_pos hb hδ)) hqm)
  obtain ⟨c,hc,hc'⟩ := exists_between (max_lt (sub_lt_self (U p) (by positivity : 0 < g/4)) hm')
  obtain ⟨hc₁,hc₂⟩ := max_lt_iff.mp hc
  refine ⟨c,(c-U q)/2,hc₁,hc',by linarith only [hc₂],(hm hq).trans_lt hc₂,?_⟩
  exact fun z hz => (hm hz).trans_lt (by linarith only [hc₂])

theorem tangent_no_low (pos : X →+ E) (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} {p : E} (ht : Tangent (m.level pos r) p)
    {g w π₀ : ℝ} (hg : 0 < g) (hw : 0 < w) (hw' : w ≤ 1)
    (hp : 0 < π₀) (hp' : π₀ ≤ 1)
    (hlow : ∃ᶠ T : ℕ in atTop, μ.real (m.hit (projectedPotential pos p)
      T (w*T) (Ici (m.level pos r p-g)) 0) ≤ 1-π₀) : False := by
  obtain ⟨b,e,hb,hb',he,ht⟩ := ht
  let A := ampCost (netConstant d) d 0
  have hA : 0 < A := zero_lt_one.trans_le (cost_ge_one (netConstant_one d) d 0)
  let ε := 1/(4*A)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK,hcount⟩ := ray_count d m.D w hp hp' hε
  have hD := m.pos
  have hk : 0 < K := hK
  obtain ⟨δ,hδ,hδ',hcost,hloss⟩ := ray_aperture_exists hw hg hD
    (by positivity : 0 < 4*m.D*K) hb
  obtain ⟨c,β,hc,hc',hβ,hq,hQ⟩ := tangent_window (m.level_continuous pos hdist hpay r)
    he hb hδ hδ' hg ht
  have hi := m.ray_initial pos hdist hpay p e he hK hb hb' hδ hδ' hw hw' hc hg hβ hQ
    hcost hloss hε hcount hlow
  let q := p+(b*δ) • e
  let P := projectedPotential pos
  have hu := mul_pos hb hδ
  have hu' := (mul_lt_of_lt_one_left hδ hb').trans hδ'
  have hlin (x y : X) : P q x-P p x-(P q y-P p y) ≤ b*δ*dist x y := by
    have hn : ‖q-p‖ = b*δ := by
      rw [show q-p = (b*δ) • e by exact add_sub_cancel_left _ _,norm_smul,he,
        Real.norm_eq_abs,abs_of_pos hu,mul_one]
    exact (abs_le.mp (projected_bound pos hdist p q x y)).2.trans (by rw [hn])
  have hinit : ∃ᶠ s in atTop, A*m.contactProb (P p) (P q) (b*δ) c s 0 ≤ 1/2 := by
    apply hi.mono
    intro s hs
    refine (mul_le_mul_of_nonneg_left hs hA.le).trans ?_
    unfold ε
    field_simp
    norm_num
  obtain ⟨a,ha,ha'⟩ := exists_between hc'
  have hr := m.upper_from_rare_contacts (P p) (P q) hu hu' hlin
    (by positivity : 0 ≤ M+m.D*‖p‖) (hpay.mono fun _ h => m.projected_payoff pos hdist p h)
    c (m.high_small pos q hpay hq) hinit (sub_pos.mpr ha)
  rw [show c+(a-c) = a by ring] at hr
  apply ha'.not_ge
  apply (m.peak_tail _ zero_le_one hpay r.horizons).upper_le
  rw [r.horizons.upper_iff μ]
  simp_rw [m.peak_failure _ _ zero_le_one,one_mul]
  exact hr

end
end FiniteRange.Games.TranslateModel
