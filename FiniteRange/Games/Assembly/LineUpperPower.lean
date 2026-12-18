import FiniteRange.Games.Assembly.LineContactDecay
import FiniteRange.Games.Assembly.LineRecordLaw
import FiniteRange.Games.Assembly.LineExteriorRate
import FiniteRange.Games.Assembly.LineSlopeLipschitz

/-! L8. At a tested coefficient the record implication and localized
contact decay give the next logarithmic power for upper deviations. -/
open Set MeasureTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lineTilt_zero (q : I→J→ℤ) (g : PayoffField ℤ I J) :
    lineTilt q g 0 = latticeGame q g := by
  simp [lineTilt,Game.tilt,latticeGame]

omit [IsProbabilityMeasure μ] in
theorem LineBoxLimit.low {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule}
    {h : ℝ→ℝ} (hl : LineBoxLimit μ q g rule h) (k : ℤ) {u : ℝ} (hu : h 0<u) :
    ∀ᵐ ω ∂μ, ∃ᶠ n : ℕ in atTop, (latticeGame q (g ω)).average rule n k<u := by
  filter_upwards [hl] with ω hw
  apply Eventually.frequently
  filter_upwards [hw 1 1 ((u-h 0)/2) one_pos one_pos (by linarith only [hu]),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |(k:ℝ)|)] with n hn hk
  have hh : |(lineTilt q (g ω) 0).average rule n k-h 0|≤(u-h 0)/2 :=
    hn k 0 (by rwa [one_mul]) (by norm_num)
  rw [lineTilt_zero] at hh
  linarith only [(abs_le.mp hh).2,hu]

theorem line_upper_power (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) (hg : Measurable g) (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) {k : ℤ} (hk : 1≤k)
    (both : Prop) {C M : ℝ} (hC : 0≤C) (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (horder : ∀ᵐ ω ∂μ, LineOrderBound q (g ω) rule C k both)
    (hl : LineBoxLimit μ q g rule h) (i : ℕ) (hQ : LineExteriorPower μ q g rule h D i)
    (hcorr : NeedsLineCorrection rule q k both → ∀ C'≥(0:ℝ), ∀ b c : ℝ, b<c →
      LineCorrectionTail μ q g D k C' c b (i+1)) {ε : ℝ} (hε : 0<ε) :
    (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | h 0+ε < (latticeGame q (g ω)).average rule n 0}) := by
  let c := h 0+ε/2
  let η := ε/2
  let u := h 0+ε/6
  let b := h 0+ε/3
  have hη : 0<η := half_pos hε
  have hu : h 0<u := lt_add_of_pos_right _ (by positivity)
  have hb : u<b := by dsimp [u,b]; linarith only [hε]
  have hc : b<c := by dsimp [b,c]; linarith only [hε]
  have hC' : 0≤C+M+|c| := by positivity
  have hf := line_contact_decay q g hd rule h hD (fun i j => by exact_mod_cast hmove i j)
    hk both hC' hM hu hb hc hpay (hl.low k hu) i hQ (fun hn => hcorr hn _ hC' _ _ hc)
  have hscale := hf.rescale (half_pos hη) one_pos
  have hprod := hscale.polynomial (Nat.succ_ne_zero i) (fun _ => measureReal_nonneg)
    (C:=2*(D:ℝ)+1) (by positivity) one_pos.le
  rw [TailKind.strong_iff]
  intro a ha
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually (hprod a ha),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((M+|c|)/(η/2)))] with n hn he ht
  rw [Real.rpow_one] at he
  have hsize : η/2*(n:ℝ)+(M+|c|)≤η*n := by
    linarith only [(div_le_iff₀' (half_pos hη)).mp ht]
  rw [show h 0+ε=c+η by dsimp [c,η]; ring]
  refine (line_record_probability q g hg hs rule hD hmove hk both hC hM hpay horder hn
    (by positivity) hsize).trans (le_trans ?_ he)
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  linarith only [hn']

end
end FiniteRange.Games
