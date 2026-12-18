import FiniteRange.Games.Assembly.PolicyPowers
import FiniteRange.Games.ShortFieldEvent

/-! L7. Take the common field event before choosing a slope, starting
site or opponent. Slope approximation costs at most twice the one-turn
Lipschitz error, also at the shorter block lengths. -/
open MeasureTheory Filter
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {q : I → J → Site d} {g : Ω → PayoffField (Site d) I J} {M D : ℝ}
  {rule : Rule} {v : moveSpan q → ℝ}

theorem common_short_horizons (hg : StandingHypotheses μ g M)
    (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D) (hc : GameConvergence μ q g rule v D)
    (ht : StrongDeviations μ q g rule v ∨ ExponentialDeviations q μ g rule v) :
    ∀ᵐ ω ∂μ, ∀ (p : moveSpan q) (A : ℕ), ∀ ε>0, ∃ T : ℕ, ∀ t≥T, ∀ x : Site d,
      dist (embed x) 0≤A*t →
      |(sampleGame q g ω p.val).average rule (shortBlockLength t) x-v p|≤ε := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense (moveSpan q)
  letI : Countable ↥S := hS.to_subtype
  have hh : ∀ᵐ ω ∂μ, ∀ (r : S) (A : ℕ), ∀ ε>0, ∃ T : ℕ, ∀ t≥T, ∀ x : Site d,
      dist (embed x) 0≤A*t →
      |(sampleGame q g ω r.val.val).average rule (shortBlockLength t) x-v r.val|≤ε :=
    ae_all_iff.mpr fun r => short_field_event
      (fun n x ω => (sampleGame q g ω r.val.val).average rule n x)
      (v r.val) (deviation_site_powers hg ht _)
  filter_upwards [hh] with ω hw p A ε he
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨r,hr,hdist⟩ := Metric.mem_closure_iff.mp (hd p) (ε/4/D) (by positivity)
  have hd₀ := (lt_div_iff₀' hD').mp hdist
  obtain ⟨T,hT⟩ := hw ⟨r,hr⟩ A (ε/2) (half_pos he)
  refine ⟨T,fun t ht x hx => ?_⟩
  have h₁ := average_tilt_lipschitz q g ω p.val r.val hb rule (shortBlockLength_pos t) x
  rw [← dist_eq_norm] at h₁
  change _ ≤ D*dist p r at h₁
  have h₂ : |(sampleGame q g ω r.val).average rule (shortBlockLength t) x-v r|≤ε/2 :=
    hT t ht x hx
  have h₃ := hc.1 r p
  rw [dist_comm r p] at h₃
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,hc.1 p r,hd₀]

theorem common_short_totals (hg : StandingHypotheses μ g M)
    (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D) (hc : GameConvergence μ q g rule v D)
    (ht : StrongDeviations μ q g rule v ∨ ExponentialDeviations q μ g rule v) :
    ∀ᵐ ω ∂μ, ∀ (p : moveSpan q) (y : Site d), ∀ ε>0, ∃ T : ℕ, ∀ t≥T, ∀ x : Site d,
      dist (embed x) (embed y)≤D*t →
      |(sampleGame q g ω p.val).total rule (shortBlockLength t) x-v p*shortBlockLength t|≤
        ε*shortBlockLength t := by
  filter_upwards [common_short_horizons hg hD hb hc ht] with ω hw p y ε he
  obtain ⟨A,hA⟩ := exists_nat_gt (D+‖embed y‖)
  obtain ⟨T,hT⟩ := hw p A ε he
  refine ⟨max T 1,fun t ht x hx => ?_⟩
  have ht' : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
  have hdist : dist (embed x) 0≤A*t := by
    have hh := dist_triangle (embed x) (embed y) 0
    rw [dist_zero_right (embed y)] at hh
    linarith only [hh,hx,mul_le_mul_of_nonneg_left ht' (norm_nonneg (embed y)),
      mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg (α:=ℝ) t)]
  have h := hT t (by omega) x hdist
  have hl : 0<(shortBlockLength t:ℝ) := by exact_mod_cast shortBlockLength_pos t
  unfold Game.average at h
  rw [div_sub' hl.ne',abs_div,abs_of_pos hl,div_le_iff₀ hl] at h
  simpa only [mul_comm (shortBlockLength t:ℝ)] using h

end
end FiniteRange.Games
