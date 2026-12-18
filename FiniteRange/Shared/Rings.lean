import FiniteRange.Shared.Split
import FiniteRange.Shared.Rapid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring

/-! Independent trials on geometric rings. We only invoke independence against
the whole preceding ball, which avoids any assumption of joint independence
from pairwise independence. -/
open Set Filter MeasureTheory ProbabilityTheory Real Metric
namespace FiniteRange.Shared

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem failure_product (E : ℕ → Set Ω) (n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ i < n, μ.real (E i) ≤ p)
    (hi : ∀ i < n, 0 < i → IndepSet {ω | ∀ j < i, ω ∈ E j} (E i) μ) :
    μ.real {ω | ∀ j < n, ω ∈ E j} ≤ p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using h 0 (by omega)
    have he : {ω | ∀ j < n+1, ω ∈ E j} = {ω | ∀ j < n, ω ∈ E j} ∩ E n := by
      ext ω
      simp only [mem_setOf_eq,mem_inter_iff]
      exact ⟨fun a => ⟨fun j hj => a j (by omega),a n (by omega)⟩,fun a j hj =>
        if he : j = n then he.symm ▸ a.2 else a.1 j (by omega)⟩
    rw [he,measureReal_def,(hi n (by omega) (by omega)).measure_inter_eq_mul,
      ENNReal.toReal_mul,pow_succ]
    exact mul_le_mul (ih (fun i h' => h i (by omega)) (fun i h' => hi i (by omega)))
      (h n (by omega)) ENNReal.toReal_nonneg (pow_nonneg hp n)

variable [PseudoMetricSpace X] {y : X} {a b r D ρ : ℝ}

def ring (y : X) (a b r : ℝ) := {x | a*r ≤ dist x y ∧ dist x y ≤ b*r}

theorem ring_separation (h : ρ < (a*D-b)*r) (x : X) (hx : x ∈ closedBall y (b*r))
    (z : X) (hz : z ∈ ring y a b (D*r)) : (a*D-b)*r ≤ dist x z ∧ ρ < dist x z := by
  have he : (a*D-b)*r ≤ dist x z := by
    linarith [mem_closedBall.mp hx,hz.1,dist_triangle_left z y x,dist_comm x z,dist_comm x y]
  exact ⟨he,h.trans_le he⟩

theorem ring_product
    (σ : Set X → MeasurableSpace Ω) (hm : Monotone σ)
    (hD : 1 < D) (hr : 0 < r) (hb : 0 ≤ b)
    (hi : ∀ t ≥ r, Indep (σ (closedBall y (b*t))) (σ (ring y a b (D*t))) μ)
    (E : ℝ → Set Ω) (n : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (he : ∀ i < n, MeasurableSet[σ (ring y a b (D^i*r))] (E (D^i*r)))
    (h : ∀ i < n, μ.real (E (D^i*r)) ≤ p) :
    μ.real {ω | ∀ j < n, ω ∈ E (D^j*r)} ≤ p^n := by
  refine failure_product (fun j => E (D^j*r)) n hp h ?_
  rintro (_|i) hi' hpos
  · omega
  have hd := le_mul_of_one_le_left hr.le (one_le_pow₀ (n := i) hD.le)
  have hh := hi _ hd
  rw [← mul_assoc D,← pow_succ'] at hh
  apply (indep_iff_forall_indepSet μ).mp hh _ _ _ (he _ hi')
  rw [show {ω | ∀ j < i+1, ω ∈ E (D^j*r)} = ⋂ j ∈ Finset.range (i+1), E (D^j*r) by
    ext ω; simp]
  apply MeasurableSet.biInter (Finset.countable_toSet _)
  intro j hj
  have hji := Finset.mem_range.mp hj
  refine (show σ (ring y a b (D^j*r)) ≤ σ (closedBall y (b*(D^i*r))) from hm ?_) _ (he j (by omega))
  intro x hx
  exact mem_closedBall.mpr (hx.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD.le (by omega)) hr.le) hb))

end FiniteRange.Shared
