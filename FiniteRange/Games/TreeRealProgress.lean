import FiniteRange.Games.TreeProgress
import FiniteRange.Games.Tilt
import FiniteRange.Games.MoveLattice
import Mathlib.Algebra.Order.Floor.Ring

/-! O1: strict positive expected progress in a real direction can be
replaced by an integer direction. Coordinate rounding has uniformly
bounded Euclidean error, independently of the scaling factor. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {A : Type*} [Fintype A] {d : ℕ}

theorem integer_direction_approximation (w : Space d) : ∃ u : Site d, ‖embed u-w‖≤Real.sqrt d := by
  let u : Site d := fun i => ⌊w i⌋
  have hc (i : Fin d) : |(u i:ℝ)-w i|≤1 := by
    have h₁ := Int.floor_le (w i)
    have h₂ := Int.lt_floor_add_one (w i)
    change (u i:ℝ)≤w i at h₁
    change w i<(u i:ℝ)+1 at h₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨u,?_⟩
  have hsq : ‖embed u-w‖^2≤(d:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
      _ = d := by simp
  have h := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

theorem tree_integral_progress (tree : TurnTree A) (q : A → Site d) (w : Space d) {a : ℝ}
    (ha : 0<a) (hgain : ∀ p : TurnTree.MaxTurnPlan tree, ∀ r : TurnTree.MinTurnPlan tree,
      a≤tree.planValue (fun l => linearPotential w (q l)) p r) :
    ∃ u : Site d, ∀ p : TurnTree.MaxTurnPlan tree, ∀ r : TurnTree.MinTurnPlan tree,
      1≤tree.planValue (fun l => linearPotential (embed u) (q l)) p r := by
  let D := ∑ l : A, ‖embed (q l)‖
  have hD : 0≤D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmove (l : A) : ‖embed (q l)‖≤D := Finset.single_le_sum (f := fun l => ‖embed (q l)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  let B := Real.sqrt d*D
  let s := (B+1)/a
  have hs : 0<s := by dsimp [s,B]; positivity
  obtain ⟨u,hu⟩ := integer_direction_approximation (s • w)
  refine ⟨u,fun p r => ?_⟩
  have hpt (l : A) : s*linearPotential w (q l)-B≤linearPotential (embed u) (q l) := by
    have h := linearPotential_bound (embed u-s • w) (q l)
    rw [← linearPotential_sub] at h
    have hscale : linearPotential (s • w) (q l)=s*linearPotential w (q l) := by
      change ⟪s • w,embed (q l)⟫=s*⟪w,embed (q l)⟫
      exact real_inner_smul_left _ _ _
    rw [hscale] at h
    have hh := h.trans (mul_le_mul hu (hmove l) (norm_nonneg _) (Real.sqrt_nonneg _))
    dsimp [B]
    linarith only [(abs_le.mp hh).1]
  have h := tree.planValue_mono p r hpt
  have he : (fun l => s*linearPotential w (q l)-B)=(fun l => s*linearPotential w (q l)+(-B)) := by
    funext l; ring
  rw [he,tree.planValue_affine] at h
  have hs' : s*a=B+1 := by dsimp [s]; field_simp
  linarith only [h,mul_le_mul_of_nonneg_left (hgain p r) hs.le,hs']

end
end FiniteRange.Games
