import FiniteRange.Games.Assembly.LineSlopeLipschitz
import FiniteRange.Games.Assembly.LineHorizonQualitative
import Mathlib.Topology.MetricSpace.Lipschitz

/-! L1/L5/L6. Limits given on a countable dense set of coefficients
extend uniquely and Lipschitz-continuously. Finite nets from that same
set give one common event for compact coefficients and proportional
intervals, for horizons and reciprocal discounts. -/
open Filter Topology Set MeasureTheory
namespace FiniteRange.Games
noncomputable section

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def LineFixedConvergence (G : Game ℤ I J) (rule : Rule) (h : ℝ) : Prop :=
  (∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ x : ℤ,
    |(x:ℝ)|≤A*n → |G.average rule n x-h|≤ε) ∧
  (∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop, ∀ x : ℤ,
    |(x:ℝ)|≤A*t → |G.discountValue rule (1/t) x-h|≤ε)

def LineCompactConvergence (G : ℝ→Game ℤ I J) (rule : Rule) (h : ℝ→ℝ) : Prop :=
  ∀ A B : ℝ, 0≤A → 0≤B → ∀ ε>0,
    (∀ᶠ n : ℕ in atTop, ∀ (x : ℤ) (p : ℝ), |(x:ℝ)|≤A*n → |p|≤B →
      |(G p).average rule n x-h p|≤ε) ∧
    (∀ᶠ t : ℝ in atTop, ∀ (x : ℤ) (p : ℝ), |(x:ℝ)|≤A*t → |p|≤B →
      |(G p).discountValue rule (1/t) x-h p|≤ε)

theorem LineFixedConvergence.at_zero {G : Game ℤ I J} {rule : Rule} {h : ℝ}
    (hc : LineFixedConvergence G rule h) :
    Tendsto (fun n : ℕ => G.average rule n 0) atTop (𝓝 h) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hc.1 0 le_rfl (ε/2) (half_pos he)] with n hn
  rw [Real.dist_eq]
  exact (hn 0 (by simp)).trans_lt (half_lt_self he)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem line_common_slope_convergence (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    {D : ℕ} (hmove : ∀ i j, |(q i j:ℝ)|≤D) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (s : Set ℝ) (hdense : Dense s) (hcount : s.Countable)
    (hc : ∀ p∈s, ∃ h : ℝ, ∀ᵐ ω ∂μ, LineFixedConvergence (lineTilt q (g ω) p) rule h) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      ∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h := by
  classical
  choose v hv using fun p : s => hc p.val p.property
  let f : ℝ→ℝ := fun p => if hp : p∈s then v ⟨p,hp⟩ else 0
  have hf (p : s) : f p.val=v p := by simp [f,p.property]
  letI : Countable s := hcount.to_subtype
  have hcommon : ∀ᵐ ω ∂μ, ∀ p : s, LineFixedConvergence (lineTilt q (g ω) p.val) rule (v p) :=
    ae_all_iff.mpr hv
  have hLip : LipschitzOnWith (D:NNReal) f s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp r hr
    obtain ⟨ω,hw⟩ := hcommon.exists
    have h₁ := (hw ⟨p,hp⟩).at_zero
    have h₂ := (hw ⟨r,hr⟩).at_zero
    have hbound : ∀ᶠ n : ℕ in atTop,
        |(lineTilt q (g ω) p).average rule n 0-(lineTilt q (g ω) r).average rule n 0|≤(D:ℝ)*dist p r := by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact lineTilt_average_lipschitz q (g ω) rule hmove p r hn 0
    have hh := le_of_tendsto (h₁.sub h₂).abs hbound
    rw [Real.dist_eq,show f p=v ⟨p,hp⟩ from hf ⟨p,hp⟩,
      show f r=v ⟨r,hr⟩ from hf ⟨r,hr⟩]
    exact hh
  obtain ⟨h,hh,hagree⟩ := hLip.extend_real
  have heq (p : s) : h p.val=v p := (hagree p.property).symm.trans (hf p)
  refine ⟨h,hh,?_⟩
  filter_upwards [hcommon,hpay] with ω hw hpay A B hA hB ε he
  let δ := ε/(4*((D:ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hcover : Icc (-B) B ⊆ ⋃ p : s, Metric.ball (p:ℝ) δ := by
    intro p _
    obtain ⟨r,hr,hrp⟩ := Metric.mem_closure_iff.mp (hdense p) δ hδ
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,by simpa [Metric.mem_ball,dist_comm] using hrp⟩
  obtain ⟨N,hN⟩ := isCompact_Icc.elim_finite_subcover (fun p : s => Metric.ball (p:ℝ) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hnear (p : ℝ) (hp : |p|≤B) : ∃ r : s, r∈N ∧ dist p r.val<δ := by
    obtain ⟨r,hr⟩ := mem_iUnion.mp (hN (abs_le.mp hp))
    obtain ⟨hrN,hrp⟩ := mem_iUnion.mp hr
    exact ⟨r,hrN,hrp⟩
  have hδ' {p : ℝ} {r : s} (hpr : dist p r.val<δ) : (D:ℝ)*dist p r.val≤ε/4 := by
    apply (mul_le_mul_of_nonneg_left hpr.le (Nat.cast_nonneg D)).trans
    dsimp [δ]
    exact (mul_le_mul_of_nonneg_right (show (D:ℝ)≤(D:ℝ)+1 by linarith) (by positivity)).trans_eq (by field_simp)
  have hH : ∀ᶠ n : ℕ in atTop, ∀ r : s, r∈N → ∀ x : ℤ, |(x:ℝ)|≤A*n →
      |(lineTilt q (g ω) r.val).average rule n x-h r.val|≤ε/2 := by
    rw [eventually_all_finset]
    intro p hp
    rw [heq p]
    exact (hw p).1 A hA _ (half_pos he)
  have hD : ∀ᶠ t : ℝ in atTop, ∀ r : s, r∈N → ∀ x : ℤ, |(x:ℝ)|≤A*t →
      |(lineTilt q (g ω) r.val).discountValue rule (1/t) x-h r.val|≤ε/2 := by
    rw [eventually_all_finset]
    intro p hp
    rw [heq p]
    exact (hw p).2 A hA _ (half_pos he)
  constructor
  · filter_upwards [hH,eventually_gt_atTop (0:ℕ)] with n hn hn' x p hx hp
    obtain ⟨r,hr,hpr⟩ := hnear p hp
    have h₁ := lineTilt_average_lipschitz q (g ω) rule hmove p r.val hn' x
    have h₂ := hn r hr x hx
    have h₃ := hh.dist_le_mul r.val p
    rw [Real.dist_eq,dist_comm r.val p] at h₃
    have hδ₀ := hδ' hpr
    let a := (lineTilt q (g ω) p).average rule n x
    let b := (lineTilt q (g ω) r.val).average rule n x
    change |a-h p|≤ε
    rw [show a-h p=(a-b)+((b-h r.val)+(h r.val-h p)) by ring]
    exact (abs_add_le _ _).trans (by
      have htri := abs_add_le (b-h r.val) (h r.val-h p)
      dsimp [a,b] at *
      push_cast at h₃
      linarith only [h₁,h₂,h₃,hδ₀,htri])
  · filter_upwards [hD,eventually_ge_atTop (1:ℝ)] with t ht ht' x p hx hp
    obtain ⟨r,hr,hpr⟩ := hnear p hp
    have ht0 : 0<t := zero_lt_one.trans_le ht'
    have h₁ := lineTilt_discount_lipschitz q (g ω) rule hM (Nat.cast_nonneg D) hpay hmove p r.val
      (show 0<1/t by positivity) ((div_le_iff₀ ht0).mpr (by linarith only [ht'])) x
    have h₂ := ht r hr x hx
    have h₃ := hh.dist_le_mul r.val p
    rw [Real.dist_eq,dist_comm r.val p] at h₃
    have hδ₀ := hδ' hpr
    let a := (lineTilt q (g ω) p).discountValue rule (1/t) x
    let b := (lineTilt q (g ω) r.val).discountValue rule (1/t) x
    change |a-h p|≤ε
    rw [show a-h p=(a-b)+((b-h r.val)+(h r.val-h p)) by ring]
    exact (abs_add_le _ _).trans (by
      have htri := abs_add_le (b-h r.val) (h r.val-h p)
      dsimp [a,b] at *
      push_cast at h₃
      linarith only [h₁,h₂,h₃,hδ₀,htri])

end
end FiniteRange.Games
