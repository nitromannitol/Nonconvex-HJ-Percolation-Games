import FiniteRange.HJ.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace FiniteRange.HJ

open scoped RealInnerProductSpace NNReal

variable {d : ℕ}

theorem plane_sub (p x y : Space d) :
    plane p x - plane p y = plane p (x - y) := by
  simp [plane, inner_sub_right]

theorem plane_sub_slope (p q x : Space d) :
    plane p x - plane q x = plane (p - q) x := by
  simp [plane, inner_sub_left]

theorem plane_lipschitz {P : ℝ} {p : Space d} (hp : ‖p‖ ≤ P) :
    SpatialLipschitz P (plane p) := by
  intro x y
  rw [plane_sub, plane]
  exact (abs_real_inner_le_norm p (x - y)).trans
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

theorem spatialLipschitz_add_const {L : ℝ} {g : Space d → ℝ}
    (hg : SpatialLipschitz L g) (c : ℝ) :
    SpatialLipschitz L (fun x => g x + c) := by
  intro x y
  rw [show g x + c - (g y + c) = g x - g y by ring]
  exact hg x y

theorem spatialLipschitz_uniformContinuous {P : ℝ} {g : Space d → ℝ}
    (hP : 0 ≤ P) (hg : SpatialLipschitz P g) : UniformContinuous g := by
  let K : ℝ≥0 := ⟨P, hP⟩
  apply LipschitzWith.uniformContinuous (K := K)
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  change dist (g x) (g y) ≤ P * dist x y
  rw [Real.dist_eq, dist_eq_norm]
  exact hg x y

theorem recover_plane_evolution (S : Evolution d) {t : ℝ} (ht : 0 < t)
    (x p : Space d) :
    plane p x - t * affineDecrease S t x p = S t (plane p) x :=
  recover_evolved ht _ _

/-- Local sup comparison of two data, with the additive constants from (F2).
This is the numerical consequence of (F3). -/
theorem local_difference_bound {S : Evolution d} {P M t e : ℝ}
    (hP : 0 ≤ P) (ht : 0 < t) (hadd : AddsConstants S) (hloc : LocalOrder S P M)
    {g f : Space d → ℝ} (hg : SpatialLipschitz P g) (hf : SpatialLipschitz P f)
    (x : Space d)
    (he : ∀ y ∈ Metric.closedBall x (M * t), |g y - f y| ≤ e) :
    |S t g x - S t f x| ≤ e := by
  have hgf : ∀ y ∈ Metric.closedBall x (M * t), g y ≤ f y + e := by
    intro y hy
    have := (abs_le.mp (he y hy)).2
    linarith
  have hfg : ∀ y ∈ Metric.closedBall x (M * t), f y ≤ g y + e := by
    intro y hy
    have := (abs_le.mp (he y hy)).1
    linarith
  have h1 := hloc g (fun y => f y + e) hg (spatialLipschitz_add_const hf e) t ht x hgf
  have h2 := hloc f (fun y => g y + e) hf (spatialLipschitz_add_const hg e) t ht x hfg
  rw [hadd t ht.le f (spatialLipschitz_uniformContinuous hP hf) e] at h1
  rw [hadd t ht.le g (spatialLipschitz_uniformContinuous hP hg) e] at h2
  dsimp at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- D5, with any lower and upper bounds on the time translate minus the
centered plane throughout the closed domain of dependence. -/
theorem affine_comparison {S : Evolution d} {P M s h a b : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hadd : AddsConstants S)
    (hsemi : IsEvolutionSemigroup S) (hloc : LocalOrder S P M)
    {g : Space d → ℝ} (hg : UniformContinuous g)
    (hgsp : SpatialLipschitz P (S s g))
    (x q : Space d) (hq : ‖q‖ ≤ P)
    (ha : ∀ y ∈ Metric.closedBall x (M * h),
      a ≤ S s g y - plane q (y - x))
    (hb : ∀ y ∈ Metric.closedBall x (M * h),
      S s g y - plane q (y - x) ≤ b) :
    a ≤ S (s + h) g x + h * affineDecrease S h x q ∧
    S (s + h) g x + h * affineDecrease S h x q ≤ b := by
  have hP := (norm_nonneg q).trans hq
  have hqu := spatialLipschitz_uniformContinuous hP (plane_lipschitz hq)
  have hl := hloc (fun y => plane q y + (a - plane q x)) (S s g)
    (spatialLipschitz_add_const (plane_lipschitz hq) _) hgsp h hh x (by
      intro y hy
      have hy' := ha y hy
      rw [← plane_sub] at hy'
      linarith)
  have hu := hloc (S s g) (fun y => plane q y + (b - plane q x))
    hgsp (spatialLipschitz_add_const (plane_lipschitz hq) _) h hh x (by
      intro y hy
      have hy' := hb y hy
      rw [← plane_sub] at hy'
      linarith)
  rw [hadd h hh.le (plane q) hqu, hsemi.2 s h hs hh.le g hg] at hl
  rw [hadd h hh.le (plane q) hqu, hsemi.2 s h hs hh.le g hg] at hu
  dsimp at hl hu
  have he := recover_plane_evolution S hh x q
  exact ⟨by linarith, by linarith⟩

/-- Numerical range of the decrease from the upper and lower affine barriers. -/
theorem affineDecrease_range_of_barriers {S : Evolution d} {t a b : ℝ}
    (ht : 0 < t) (x p : Space d)
    (hl : plane p x - t * b ≤ S t (plane p) x)
    (hu : S t (plane p) x ≤ plane p x - t * a) :
    a ≤ affineDecrease S t x p ∧ affineDecrease S t x p ≤ b := by
  unfold affineDecrease decrease
  constructor
  · rw [le_div_iff₀ ht]
    linarith
  · rw [div_le_iff₀ ht]
    linarith

/-- D8(ii), slope estimate at positive times from (F2) and (F3).
The two planes are centered at the observation point. -/
theorem affineDecrease_slope_bound {S : Evolution d} {P M t : ℝ}
    (ht : 0 < t) (hadd : AddsConstants S) (hloc : LocalOrder S P M)
    (x p q : Space d) (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ P) :
    |affineDecrease S t x p - affineDecrease S t x q| ≤ M * ‖p - q‖ := by
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  let g : Space d → ℝ := fun y => plane p y + (-plane p x)
  let f : Space d → ℝ := fun y => plane q y + (-plane q x)
  have hg : SpatialLipschitz P g := spatialLipschitz_add_const (plane_lipschitz hp) _
  have hf : SpatialLipschitz P f := spatialLipschitz_add_const (plane_lipschitz hq) _
  have hbase : ∀ y ∈ Metric.closedBall x (M * t),
      |g y - f y| ≤ (M * ‖p - q‖) * t := by
    intro y hy
    have hdist : ‖y - x‖ ≤ M * t := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
    have heq : g y - f y = plane (p - q) (y - x) := by
      change plane p y + (-plane p x) - (plane q y + (-plane q x)) = _
      simp only [plane, inner_sub_left, inner_sub_right]
      ring
    rw [heq, plane]
    calc
      _ ≤ ‖p - q‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖p - q‖ * (M * t) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ = (M * ‖p - q‖) * t := by ring
  have h := local_difference_bound hP ht hadd hloc hg hf x hbase
  have hgp : S t g x = S t (plane p) x - plane p x := by
    rw [show g = fun y => plane p y + (-plane p x) from rfl,
      hadd t ht.le (plane p) (spatialLipschitz_uniformContinuous hP (plane_lipschitz hp))]
    ring
  have hfq : S t f x = S t (plane q) x - plane q x := by
    rw [show f = fun y => plane q y + (-plane q x) from rfl,
      hadd t ht.le (plane q) (spatialLipschitz_uniformContinuous hP (plane_lipschitz hq))]
    ring
  rw [hgp, hfq] at h
  unfold affineDecrease decrease
  rw [← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  rw [show plane p x - S t (plane p) x - (plane q x - S t (plane q) x) =
    -(S t (plane p) x - plane p x - (S t (plane q) x - plane q x)) by ring, abs_neg]
  exact h

/-- D8(i), space-time modulus. The input estimates are the spatial, temporal,
and initial-trace estimates from (F1) and (F2). -/
theorem affineDecrease_space_time_bound {S : Evolution d} {P L A s t : ℝ}
    (ht : 0 < t) (hts : t ≤ s) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (p x y : Space d) (hp : ‖p‖ ≤ P)
    (hspace : SpatialLipschitz L (S t (plane p)))
    (htime : |S s (plane p) x - S t (plane p) x| ≤ A * (s - t))
    (htrace : |plane p x - S t (plane p) x| ≤ A * t) :
    |affineDecrease S t x p - affineDecrease S t y p| +
    |affineDecrease S s x p - affineDecrease S t x p| ≤
      ((P + L + 2 * A) * (‖x - y‖ + s - t)) / t := by
  have hs : 0 < s := ht.trans_le hts
  have hDt : |affineDecrease S t x p| ≤ A := by
    unfold affineDecrease decrease
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact htrace
  have hsp :
      |affineDecrease S t x p - affineDecrease S t y p| ≤
        (P + L) * ‖x - y‖ / t := by
    unfold affineDecrease decrease
    rw [← sub_div, abs_div, abs_of_pos ht]
    apply div_le_div_of_nonneg_right _ ht.le
    rw [show plane p x - S t (plane p) x - (plane p y - S t (plane p) y) =
      (plane p x - plane p y) - (S t (plane p) x - S t (plane p) y) by ring]
    calc
      _ ≤ |plane p x - plane p y| + |S t (plane p) x - S t (plane p) y| :=
        abs_sub _ _
      _ ≤ P * ‖x - y‖ + L * ‖x - y‖ := add_le_add (plane_lipschitz hp x y) (hspace x y)
      _ = _ := by ring
  have htmod :
      |affineDecrease S s x p - affineDecrease S t x p| ≤ 2 * A * (s - t) / t := by
    have heq : affineDecrease S s x p - affineDecrease S t x p =
        ((S t (plane p) x - S s (plane p) x) -
          (s - t) * affineDecrease S t x p) / s := by
      unfold affineDecrease decrease
      field_simp
      ring
    rw [heq, abs_div, abs_of_pos hs]
    have hn :
        |S t (plane p) x - S s (plane p) x -
          (s - t) * affineDecrease S t x p| ≤ 2 * A * (s - t) := by
      calc
        _ ≤ |S t (plane p) x - S s (plane p) x| +
          |(s - t) * affineDecrease S t x p| := abs_sub _ _
        _ ≤ A * (s - t) + (s - t) * A := by
          rw [abs_sub_comm (S t (plane p) x), abs_mul, abs_of_nonneg (sub_nonneg.mpr hts)]
          exact add_le_add htime (mul_le_mul_of_nonneg_left hDt (sub_nonneg.mpr hts))
        _ = _ := by ring
    calc
      _ ≤ 2 * A * (s - t) / s := div_le_div_of_nonneg_right hn hs.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr hts)) ht hts
  have hP : 0 ≤ P := (norm_nonneg p).trans hp
  calc
    _ ≤ (P + L) * ‖x - y‖ / t + 2 * A * (s - t) / t := add_le_add hsp htmod
    _ = ((P + L) * ‖x - y‖ + 2 * A * (s - t)) / t := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ ht.le
      nlinarith [mul_nonneg (add_nonneg hP hL) (sub_nonneg.mpr hts),
        mul_nonneg hA (norm_nonneg (x - y))]

end FiniteRange.HJ
