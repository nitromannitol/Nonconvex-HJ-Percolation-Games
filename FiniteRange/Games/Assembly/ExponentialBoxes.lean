import FiniteRange.Games.Assembly.BallLevels
import FiniteRange.Games.Assembly.ProportionalAE
import FiniteRange.Games.Assembly.ExponentialRate

/-! O3. The exponential class is stable under finite unions, and
the same single-block estimate gives exponential discount bounds. -/
open Filter MeasureTheory Real
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

def expHorizons : Rate (atTop : Filter ℕ) where
  small f := ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, f n ≤ C*exp (-c*n)
  zero := ⟨1,1,one_pos,one_pos,Eventually.of_forall fun n => by positivity⟩
  mono h hg := by
    obtain ⟨c,C,hc,hC,hh⟩ := hg
    exact ⟨c,C,hc,hC,h.mp (hh.mono fun _ h₁ h₂ => h₂.trans h₁)⟩
  add hf hg := by
    obtain ⟨c,C,hc,hC,hf⟩ := hf
    obtain ⟨b,B,hb,hB,hg⟩ := hg
    refine ⟨min c b,C+B,lt_min hc hb,by positivity,?_⟩
    filter_upwards [hf,hg] with n hn hn'
    rw [add_mul]
    exact add_le_add (hn.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left c b)) (Nat.cast_nonneg n))) hC.le))
      (hn'.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right c b)) (Nat.cast_nonneg n))) hB.le))
  proper := by
    rintro ⟨c,C,hc,hC,hh⟩
    exact (TailKind.strong 0).horizons.proper (exponential_strong 0 hC hc hh)

variable {X I J P Ω : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def ExponentialDiscount (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) (μ : Measure Ω) :=
  ∀ A≥0, ∀ ε>0, ∃ c C : ℝ, 0<c ∧ 0<C ∧
    ∀ᶠ t : ℝ in atTop, μ.real (discountBad G rule origin h A ε t)≤C*exp (-c*t)

theorem exp_discount (G : Ω→P→Game X I J) (rule : Rule) (origin : X)
    (h : P→ℝ) {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hh : ∀ p, |h p|≤M)
    (hpay : ∀ᵐ ω ∂μ, ∀ p x i j, |(G ω p).reward x i j|≤M)
    (hmove : ∀ᵐ ω ∂μ, ∀ p x i j, dist ((G ω p).next x i j) x≤D)
    (he : ExponentialHorizon G rule origin h μ) : ExponentialDiscount G rule origin h μ := by
  intro A hA ε hε
  obtain ⟨δ,A',hδ,hA',hdom⟩ := discount_bad_domination G rule origin h hM hD hA hε hh hpay hmove
  obtain ⟨c,C,hc,hC,hb⟩ := he A' hA' (ε/2) (half_pos hε)
  refine ⟨c*δ/2,C,by positivity,hC,?_⟩
  filter_upwards [hdom,(block_age_top hδ).eventually hb,block_age_lower hδ] with t ht ht' hl
  apply (ht.trans ht').trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl hc.le]

end
end FiniteRange.Games
