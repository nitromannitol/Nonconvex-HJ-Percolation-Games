import FiniteRange.Games.Assembly.DiscountTest
import FiniteRange.Games.Assembly.WeightLower

/-! H10. Rescale the horizon probability estimate at the
single block length floor(δ*t). Every tail class keeps its own exponent. -/
open Real Filter MeasureTheory FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section

theorem block_age_top {δ : ℝ} (hδ : 0<δ) :
    Tendsto (fun t : ℝ => ⌊δ*t⌋₊) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop ((n:ℝ)/δ)] with t ht
  exact Nat.le_floor (by linarith only [(div_le_iff₀ hδ).mp ht])

theorem block_age_lower {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ t : ℝ in atTop, δ*t/2≤(⌊δ*t⌋₊:ℝ) := by
  filter_upwards [eventually_ge_atTop (2/δ)] with t ht
  linarith only [(div_le_iff₀ hδ).mp ht,Nat.lt_floor_add_one (δ*t)]

theorem block_age_log_lower {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ t : ℝ in atTop, 0<(⌊δ*t⌋₊:ℝ) ∧ log t/2≤log (⌊δ*t⌋₊:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,block_age_lower hδ,
    tendsto_log_atTop.eventually (eventually_ge_atTop (-2*log (δ/2)))] with t ht hfloor hlarge
  have hh : 0<δ/2*t := by positivity
  have hle : δ/2*t≤(⌊δ*t⌋₊:ℝ) := by linarith only [hfloor]
  have hlog := log_le_log hh hle
  rw [log_mul (by positivity : δ/2≠0) ht.ne'] at hlog
  exact ⟨hh.trans_le hle,by linarith only [hlog,hlarge]⟩

theorem TailKind.small.block_age {r : TailKind} {f : ℕ→ℝ}
    (hf : r.small atTop Nat.cast f) {δ : ℝ} (hδ : 0<δ) :
    r.small atTop id (fun t : ℝ => f ⌊δ*t⌋₊) := by
  obtain ⟨γ,hγ,h⟩ := hf
  refine ⟨γ,hγ,?_⟩
  have hφ := block_age_top hδ
  obtain ⟨c,hc,hw⟩ := TailKind.weight_lower (TailKind.nonneg hγ)
  refine h.change_time hφ hc ?_
  filter_upwards [hw,block_age_log_lower hδ,
    tendsto_log_atTop.eventually (eventually_ge_atTop 0)] with t hwt hl hlog
  exact hwt _ (by linarith only [hl.2,hlog])

variable {X I J P Ω : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem discount_tail_of_horizon (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hh : ∀ p, |h p|≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ p x i j, |(G ω p).reward x i j|≤M)
    (hmove : ∀ᵐ ω ∂μ, ∀ p x i j, dist ((G ω p).next x i j) x≤D)
    (r : TailKind)
    (htail : ∀ A≥0, ∀ ε>0, r.small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G rule origin h A ε n))) :
    ∀ A≥0, ∀ ε>0, r.small atTop id
      (fun t : ℝ => μ.real (discountBad G rule origin h A ε t)) := by
  intro A hA ε he
  obtain ⟨δ,A',hδ,hA',hdom⟩ :=
    discount_bad_domination G rule origin h hM hD hA he hh hpay hmove
  have hb := (htail A' hA' (ε/2) (half_pos he)).block_age hδ
  exact (r.rate tendsto_id).mono hdom hb

end
end FiniteRange.Games
