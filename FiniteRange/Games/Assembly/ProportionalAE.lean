import FiniteRange.Games.Assembly.HorizonSequence
import FiniteRange.Games.AgeInterpolation
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! H10. Countably many proportional radii and tolerances suffice on
a common full-probability event. Interpolate the selected ages, then
apply the same quantitative block test uniformly over all parameters. -/
open Filter Set Real MeasureTheory FiniteRange.Shared
open scoped ENNReal
namespace FiniteRange.Games
noncomputable section
variable {X I J P Ω : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def ExponentialHorizon (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (μ : Measure Ω) :=
  ∀ A≥0, ∀ ε>0, ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ᶠ n : ℕ in atTop, μ.real (horizonBad G rule origin h A ε n)≤C*exp (-c*n)

def HorizonConverges (G : P→Game X I J) (rule : Rule) (origin : X) (h : P→ℝ) :=
  ∀ A≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop,
    ∀ p x, dist x origin≤A*n → |(G p).average rule n x-h p|≤ε

def DiscountConverges (G : P→Game X I J) (rule : Rule) (origin : X) (h : P→ℝ) :=
  ∀ A≥0, ∀ ε>0, ∀ᶠ t : ℝ in atTop,
    ∀ p x, dist x origin≤A*t → |(G p).discountValue rule (1/t) x-h p|≤ε

/-- A family of bad events at a prescribed sequence of ages. No
measurability restriction on the parameter family is needed because
the sum controls their outer measures. -/
theorem horizon_ae_on_sequence (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (seq : ℕ→ℕ)
    (hsum : ∀ A≥0, ∀ ε>0,
      Summable (fun j => μ.real (horizonBad G rule origin h A ε (seq j)))) :
    ∀ᵐ ω ∂μ, ∀ A≥0, ∀ ε>0, ∀ᶠ j : ℕ in atTop,
      ∀ p x, dist x origin≤A*seq j → |(G ω p).average rule (seq j) x-h p|≤ε := by
  have ha (D k : ℕ) : ∀ᵐ ω ∂μ,
      ∀ᶠ j : ℕ in atTop, ∀ p x, dist x origin≤(D:ℝ)*seq j →
        |(G ω p).average rule (seq j) x-h p|≤1/((k:ℝ)+1) := by
    let ε := 1/((k:ℝ)+1)
    have he : 0<ε := by dsimp [ε]; positivity
    let E := fun j => horizonBad G rule origin h D ε (seq j)
    have hs : Summable (fun j => μ.real (E j)) := hsum D (Nat.cast_nonneg _) ε he
    have hl : (∑' j, μ (E j))≠∞ := by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hs.tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hl] with ω hw
    filter_upwards [hw] with j hj p x hx
    exact le_of_not_gt fun h => hj ⟨p,x,hx,h⟩
  have hall := ae_all_iff.mpr (fun D => ae_all_iff.mpr (ha D))
  filter_upwards [hall] with ω hw A hA ε hε
  obtain ⟨D,hD⟩ := exists_nat_gt A
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : 1/((k:ℝ)+1)≤ε := by
    apply (div_le_iff₀ (by positivity : 0<(k:ℝ)+1)).mpr
    have hh := (div_lt_iff₀ hε).mp hk
    nlinarith only [hh,hε]
  filter_upwards [hw D k] with j hj p x hx
  exact (hj p x (hx.trans (mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg _)))).trans hk'

theorem horizon_ae_of_tail (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ p x i j, |(G ω p).reward x i j|≤M)
    (r : TailKind)
    (htail : ∀ A≥0, ∀ ε>0, r.small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G rule origin h A ε n))) :
    ∀ᵐ ω ∂μ, HorizonConverges (G ω) rule origin h := by
  have ha := horizon_ae_on_sequence (μ:=μ) G rule origin h stretchedAge
    (fun A hA ε hε => TailKind.summable_stretched (r:=r) (f:=fun n => μ.real (horizonBad G rule origin h A ε n)) (htail A hA ε hε) (fun _ => measureReal_nonneg))
  filter_upwards [ha,hpay] with ω hw hpay
  exact Game.interpolate_proportional_horizons (G ω) rule hM hpay stretchedAge stretchedAge_pos
    stretchedAge_mono stretchedAge_top stretchedAge_gap origin h hw

theorem horizon_ae_of_exp (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (htail : ExponentialHorizon G rule origin h μ) :
    ∀ᵐ ω ∂μ, HorizonConverges (G ω) rule origin h := by
  apply horizon_ae_on_sequence G rule origin h id
  intro A hA ε hε
  obtain ⟨c,C,hc,hC,ht⟩ := htail A hA ε hε
  have hs : Summable (fun n : ℕ => C*exp (-c*n)) := by
    have hh := (summable_geometric_of_lt_one (exp_pos (-c)).le
      (by rw [← exp_zero,exp_lt_exp]; linarith only [hc])).mul_left C
    exact hh.congr fun n => by rw [← exp_nat_mul,mul_comm (n:ℝ)]
  exact Summable.of_norm_bounded_eventually_nat hs
    (ht.mono fun n hn => by simpa only [Real.norm_of_nonneg measureReal_nonneg,id_eq] using hn)

theorem uniform_discount_of_horizons (G : P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) {M D : ℝ} (hM : 0≤M) (hD : 0≤D)
    (hh : ∀ p, |h p|≤M)
    (hpay : ∀ p x i j, |(G p).reward x i j|≤M)
    (hmove : ∀ p x i j, dist ((G p).next x i j) x≤D)
    (hhor : HorizonConverges G rule origin h) :
    DiscountConverges G rule origin h := by
  intro A hA ε hε
  obtain ⟨δ,A',hδ,hA',ht⟩ := discount_test_parameters (X:=X) (I:=I) (J:=J) hM hD hA hε
  filter_upwards [ht,(block_age_top hδ).eventually (hhor A' hA' (ε/2) (half_pos hε))]
    with t htest hgood p x hx
  exact htest (G p) rule origin (h p) (hh p) (hpay p) (hmove p) (hgood p) x hx

theorem proportional_ae_of_tail (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hh : ∀ p, |h p|≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ p x i j, |(G ω p).reward x i j|≤M)
    (hmove : ∀ᵐ ω ∂μ, ∀ p x i j, dist ((G ω p).next x i j) x≤D)
    (r : TailKind)
    (htail : ∀ A≥0, ∀ ε>0, r.small atTop Nat.cast
      (fun n : ℕ => μ.real (horizonBad G rule origin h A ε n))) :
    ∀ᵐ ω ∂μ, HorizonConverges (G ω) rule origin h ∧ DiscountConverges (G ω) rule origin h := by
  filter_upwards [horizon_ae_of_tail G rule origin h hM hpay r htail,hpay,hmove]
    with ω hhor hp hm
  exact ⟨hhor,uniform_discount_of_horizons (G ω) rule origin h hM hD hh hp hm hhor⟩

theorem proportional_ae_of_exp (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hh : ∀ p, |h p|≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ p x i j, |(G ω p).reward x i j|≤M)
    (hmove : ∀ᵐ ω ∂μ, ∀ p x i j, dist ((G ω p).next x i j) x≤D)
    (htail : ExponentialHorizon G rule origin h μ) :
    ∀ᵐ ω ∂μ, HorizonConverges (G ω) rule origin h ∧ DiscountConverges (G ω) rule origin h := by
  filter_upwards [horizon_ae_of_exp G rule origin h htail,hpay,hmove] with ω hhor hp hm
  exact ⟨hhor,uniform_discount_of_horizons (G ω) rule origin h hM hD hh hp hm hhor⟩

end
end FiniteRange.Games
