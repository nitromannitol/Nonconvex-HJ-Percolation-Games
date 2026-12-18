import FiniteRange.Shared.Rings
import FiniteRange.Shared.LogTail

/-! Turning a uniform previous-order error at one radius into a next-order
error at one center. The same calculation allows a nonlogarithmic window. -/
open Set Filter MeasureTheory ProbabilityTheory Real Metric
namespace FiniteRange.Shared

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [PseudoMetricSpace X] {y : X} {a b r D L : ℝ}

theorem in_window (hD : 1 < D) (hr : 0 < r) {i : ℕ} (hi : i < ⌈L/log D⌉₊) :
    D^i*r ∈ Icc r (r * exp L) := by
  refine ⟨le_mul_of_one_le_left hr.le (one_le_pow₀ hD.le),?_⟩
  rw [mul_comm r]
  apply mul_le_mul_of_nonneg_right _ hr.le
  rw [← log_le_iff_le_exp (pow_pos (zero_lt_one.trans hD) _),log_pow]
  exact ((lt_div_iff₀ (log_pos hD)).mp (Nat.lt_ceil.mp hi)).le

theorem amplify_at
    (σ : Set X → MeasurableSpace Ω) (hm : Monotone σ)
    (hD : 1 < D) (hr : 0 < r) (hb : 0 ≤ b)
    (hi : ∀ t ≥ r, Indep (σ (closedBall y (b*t))) (σ (ring y a b (D*t))) μ)
    (E : ℝ → Set Ω) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ R ∈ Icc r (r*exp L), MeasurableSet[σ (ring y a b R)] (E R))
    (h : ∀ R ∈ Icc r (r*exp L), μ.real (E R) ≤ exp (-(B * log D))) :
    μ.real {ω | ∀ R ∈ Icc r (r*exp L), ω ∈ E R} ≤ exp (-(B*L)) := by
  let n := ⌈L/log D⌉₊
  have hn : L ≤ n * log D := (div_le_iff₀ (log_pos hD)).mp (Nat.le_ceil _)
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
    ((ring_product σ hm hD hr hb hi E n (exp_pos _).le
      (fun _ hu => he _ (in_window hD hr hu))
      (fun _ hu => h _ (in_window hD hr hu))).trans ?_)
  · exact fun _ hω _ hu => hω _ (in_window hD hr hu)
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hn hB]

variable {ι : Type*} {F : Filter ι} {T : ι → ℝ} {k : ℕ}

/-- Uniform in an arbitrary set of centers indexed by time. For k=0 the
one-radius assumption is just a uniform vanishing bound. -/
theorem amplify_log
    (σ : Set X → MeasurableSpace Ω) (hm : Monotone σ)
    (hD : 1 < D) (hb : 0 ≤ b) {c : ℝ} (hc : 0 < c)
    (hT : Tendsto T F atTop) (r₀ : ι → ℝ)
    (Y : ι → Set X) (E : ι → X → ℝ → Set Ω)
    (hi : ∀ᶠ t in F, 0 < r₀ t ∧ ∀ y ∈ Y t, ∀ s ≥ r₀ t,
      Indep (σ (closedBall y (b*s))) (σ (ring y a b (D*s))) μ)
    (he : ∀ᶠ t in F, ∀ y ∈ Y t, ∀ R ∈ Icc (r₀ t) (r₀ t*exp (c*log (T t))),
      MeasurableSet[σ (ring y a b R)] (E t y R))
    (h : ∀ B : ℝ, 0 < B → ∀ᶠ t in F, ∀ y ∈ Y t,
      ∀ R ∈ Icc (r₀ t) (r₀ t*exp (c*log (T t))),
      μ.real (E t y R) ≤ exp (-B * log (T t)^k)) :
    ∀ A : ℝ, 0 < A → ∀ᶠ t in F, ∀ y ∈ Y t,
      μ.real {ω | ∀ R ∈ Icc (r₀ t) (r₀ t*exp (c*log (T t))), ω ∈ E t y R} ≤
        exp (-A * log (T t)^(k+1)) := by
  intro A hA
  have hd := log_pos hD
  filter_upwards [hi,he,h (A / c * log D) (by positivity),
    hT.eventually (eventually_ge_atTop 1)] with t ht he' h' ht' y hy
  have hlog := log_nonneg ht'
  refine le_trans (amplify_at σ hm hD ht.1 hb (ht.2 y hy) _
    (B := A/c * log (T t)^k) (by positivity) (he' y hy) ?_) ?_
  · intro R hR
    convert h' y hy R hR using 2
    ring
  apply exp_le_exp.mpr
  rw [pow_succ]
  exact le_of_eq (by field_simp)

end FiniteRange.Shared
