import FiniteRange.HJ.Affine
import Mathlib.Topology.Order.Compact

noncomputable section

namespace FiniteRange.HJ
open scoped NNReal

variable {d : ℕ}

/-- Height of the remaining admissible time above a spatial point in the
backward cone. -/
def contactCap (T M : ℝ) (x : Space d) : ℝ := max (T - ‖x‖ / M) 0

theorem contactCap_nonneg (T M : ℝ) (x : Space d) :
    0 ≤ contactCap T M x := le_max_right _ _

theorem contactCap_lipschitz (T : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    SpatialLipschitz 1 (contactCap (d := d) T M) := by
  intro x y
  have hM' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  unfold contactCap
  calc
    _ ≤ |(T - ‖x‖ / M) - (T - ‖y‖ / M)| := abs_max_sub_max_le_abs _ _ _
    _ = |‖y‖ - ‖x‖| / M := by
      rw [show T - ‖x‖ / M - (T - ‖y‖ / M) = (‖y‖ - ‖x‖) / M by
        ring, abs_div, abs_of_pos hM']
    _ ≤ ‖y - x‖ / M := div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) hM'.le
    _ ≤ ‖y - x‖ := (div_le_iff₀ hM').mpr (by
      nlinarith [mul_nonneg (norm_nonneg (y - x)) (sub_nonneg.mpr hM)])
    _ = 1 * ‖x - y‖ := by rw [norm_sub_rev, one_mul]

/-- A point in the cone with at least `h` remaining positive time gives
admissibility of the reduced time throughout its entire backward base ball. -/
theorem contactCap_step {T M s h : ℝ} (hM : 0 < M)
    {x y : Space d} (hh : 0 ≤ h) (hhs : h < s)
    (hs : s ≤ contactCap T M x) (hy : y ∈ Metric.closedBall x (M * h)) :
    s - h ≤ contactCap T M y := by
  have hs' : 0 < s := hh.trans_lt hhs
  have hcap : s ≤ T - ‖x‖ / M := by
    rw [contactCap, le_max_iff] at hs
    exact hs.resolve_right (not_le.mpr hs')
  have hdist : ‖y - x‖ ≤ M * h := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hy
  have hnorm := norm_sub_norm_le y x
  have hsum : ‖y‖ / M ≤ ‖x‖ / M + h := by
    apply (div_le_iff₀ hM).mpr
    calc
      ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by linarith
      _ ≤ ‖x‖ + M * h := by linarith
      _ = (‖x‖ / M + h) * M := by field_simp
  exact (show s - h ≤ T - ‖y‖ / M by linarith).trans (le_max_left _ _)

/-- Maximizing over the variable admissible time interval preserves the spatial
modulus, with a contribution from moving the maximizing time. This is the
first estimate in D7. -/
theorem contact_maximum_of_lipschitz (F : Space d → ℝ → ℝ) (T M C : ℝ)
    (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hspace : ∀ s ≥ 0, SpatialLipschitz C (fun x => F x s))
    (htime : ∀ x s t, 0 ≤ s → 0 ≤ t → |F x s - F x t| ≤ C * |s - t|) :
    ∃ D : Space d → ℝ, SpatialLipschitz (2 * C) D ∧
      (∀ x, ∃ s ∈ Set.Icc 0 (contactCap T M x), D x = F x s) ∧
      (∀ x s, s ∈ Set.Icc 0 (contactCap T M x) → F x s ≤ D x) := by
  have hex : ∀ x, ∃ s ∈ Set.Icc 0 (contactCap T M x),
      IsMaxOn (F x) (Set.Icc 0 (contactCap T M x)) s := by
    intro x
    have hL : LipschitzOnWith (⟨C, hC⟩ : ℝ≥0) (F x)
        (Set.Icc 0 (contactCap T M x)) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro s hs t ht
      change dist (F x s) (F x t) ≤ C * dist s t
      simp only [Real.dist_eq]
      exact htime x s t hs.1 ht.1
    exact isCompact_Icc.exists_isMaxOn
      ⟨0, le_rfl, contactCap_nonneg T M x⟩ hL.continuousOn
  choose τ hτ hmax using hex
  let D : Space d → ℝ := fun x => F x (τ x)
  have hle : ∀ x s, s ∈ Set.Icc 0 (contactCap T M x) → F x s ≤ D x := by
    intro x s hs
    exact hmax x hs
  have hd : ∀ x y, D x - D y ≤ (2 * C) * ‖x - y‖ := by
    intro x y
    let σ := min (τ x) (contactCap T M y)
    have hσ0 : 0 ≤ σ := le_min (hτ x).1 (contactCap_nonneg T M y)
    have hσy : σ ∈ Set.Icc 0 (contactCap T M y) := ⟨hσ0, min_le_right _ _⟩
    have hσx : σ ≤ τ x := min_le_left _ _
    have hcap := contactCap_lipschitz (d := d) T hM x y
    have hσ : |τ x - σ| ≤ ‖x - y‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hσx)]
      by_cases ha : τ x ≤ contactCap T M y
      · simp [σ, min_eq_left ha]
      · have hb : contactCap T M y ≤ τ x := le_of_not_ge ha
        rw [show σ = contactCap T M y from min_eq_right hb]
        calc
          τ x - contactCap T M y ≤ contactCap T M x - contactCap T M y :=
            sub_le_sub_right (hτ x).2 _
          _ ≤ |contactCap T M x - contactCap T M y| := le_abs_self _
          _ ≤ _ := by simpa using hcap
    have ht := (le_abs_self (F x (τ x) - F x σ)).trans
      ((htime x (τ x) σ (hτ x).1 hσ0).trans (mul_le_mul_of_nonneg_left hσ hC))
    have hx := (le_abs_self (F x σ - F y σ)).trans (hspace σ hσ0 x y)
    have hy := hle y σ hσy
    change F x (τ x) - F y (τ y) ≤ _
    change F y σ ≤ F y (τ y) at hy
    linarith
  refine ⟨D, ?_, ?_, hle⟩
  · intro x y
    rw [abs_sub_le_iff]
    exact ⟨hd x y, by simpa only [norm_sub_rev] using hd y x⟩
  · intro x
    exact ⟨τ x, hτ x, rfl⟩

end FiniteRange.HJ
