import FiniteRange.Games.Assembly.WindowTest
import FiniteRange.Games.Assembly.RingRate

/-! H8. Small upper tails at a finite list of slopes, tested at
every allowed age and position of one enlarged annulus. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def PriorUpper (i : ℕ) (b : ℝ) (p : X →+ ℝ) :=
  ∀ A : ℝ, 1 ≤ A → ∀ u : ℝ, b < u →
    Rapid atTop (fun n : ℕ => log n ^ i)
      (fun n => μ.real (m.hit p n (A*n) (Ioi u) 0))

theorem prior_window {i : ℕ} {b j : ℝ} (hj : 2 ≤ j)
    {p : X →+ ℝ} (hp : m.PriorUpper i b p)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᵐ ω ∂μ, ∀ x r s, |((m.game ω).tilt p).reward x r s| ≤ M)
    {L : ℕ → ℝ} (hL : ∀ᶠ n : ℕ in atTop, L n ≤ log n/4)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ R : ℝ, N*exp (-L N) ≤ R → ∀ a : X,
      μ.real (m.window p (1/j) 1 R (2*R) (b+1/j) a) ≤ exp (-B*log N^i) := by
  have hj' : 0 < j := by linarith only [hj]
  let ε := 1/(2*j)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨K,hK⟩ := m.window_bound p hM hb (show 0 < 1/j by positivity) one_pos he
  have hprior := hp (4*j) (by linarith only [hj]) (b+ε) (lt_add_of_pos_right _ he)
  have hA := rapid_window hprior (a := 1/j/2) (by positivity)
    (show 0 < B+K by positivity)
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp hK
  filter_upwards [hL,(ring_min_top hL).eventually (eventually_ge_atTop R₀),hA,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
      with N hn hmin hprob hlog R hR a
  have hc := absorb_count (one_le_pow₀ (show 1 ≤ log N from hlog) (n := i))
    (Nat.cast_nonneg (α := ℝ) K) B
  rw [show b+1/j=b+ε+ε by unfold ε; ring]
  refine (hR₀ R (hmin.trans hR) (2*R) (b+ε) _ (exp_pos _).le ?_ a).trans hc
  intro n hl _
  apply le_trans _ (hprob (L N) R hn hR n hl)
  have hr : 2*R ≤ 4*j*n := by
    rw [show 1/j/2*R = R/(2*j) by ring] at hl
    linarith only [(div_le_iff₀ (by positivity : 0 < 2*j)).mp hl]
  exact measureReal_mono fun _ ⟨x,hx,hh⟩ => ⟨x,hx.trans hr,hh⟩

theorem prior_ring {i : ℕ} {b j : ℝ} (hj : 2 ≤ j)
    (P : Finset (X →+ ℝ)) (hp : ∀ p ∈ P, m.PriorUpper i b p)
    (hb : ∀ p ∈ P, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂μ, ∀ x r s, |((m.game ω).tilt p).reward x r s| ≤ M)
    {L : ℕ → ℝ} (hL : ∀ᶠ n : ℕ in atTop, L n ≤ log n/4)
    {B : ℝ} (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ a : X, ∀ R : ℝ, N*exp (-L N) ≤ R →
      μ.real (m.ringBad P (b+1/j) j R a) ≤ exp (-B*log N^i) := by
  have hA : ∀ᶠ N : ℕ in atTop, ∀ p ∈ P, ∀ R : ℝ, N*exp (-L N) ≤ R → ∀ a : X,
      μ.real (m.window p (1/j) 1 R (2*R) (b+1/j) a) ≤ exp (-(B+P.card)*log N^i) := by
    apply (Filter.eventually_all_finset P).mpr
    intro p h
    obtain ⟨M,hM,hpay⟩ := hb p h
    exact m.prior_window hj (hp p h) hM hpay hL (by positivity)
  filter_upwards [hA,(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with N hn hlog a R hR
  exact (cover_probability (E := fun p => m.window p (1/j) 1 R (2*R) (b+1/j) a)
    P (fun _ h => m.ring_to_window P a h) (fun p h => hn p h R hR a)).trans
    (absorb_count (one_le_pow₀ (show 1 ≤ log N from hlog)) (Nat.cast_nonneg _) B)

end
end FiniteRange.Games.TranslateModel
