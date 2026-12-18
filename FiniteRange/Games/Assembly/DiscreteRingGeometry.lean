import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The deterministic geometry in Games H8. Probability and finite-range
inputs apply to the enlarged test and its indicated annular support. -/
open Set Metric
namespace FiniteRange.Games
noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- Enlargement of the observation annulus includes the original
tests about a nearby center of the deterministic net. -/
theorem ring_rounding {x y a : X} {R j D : ℝ} {k : ℕ}
    (hR : 0 < R) (hj : 2 ≤ j)
    (ha : dist y a ≤ R/(4*j))
    (hlo : R/j ≤ dist x y) (hhi : dist x y ≤ R)
    (hk : D*k ≤ dist x y/8) :
    R/(2*j) ≤ dist x a ∧ dist x a ≤ 2*R ∧ D*k ≤ dist x a/4 := by
  have hj0 : 0 < j := by linarith
  have hδ : 0 ≤ R/(4*j) := by positivity
  have h₁ := dist_triangle x y a
  have h₂ := dist_triangle x a y
  rw [dist_comm a y] at h₂
  have he₁ : R/j = 4*(R/(4*j)) := by ring
  have he₂ : R/(2*j) = 2*(R/(4*j)) := by ring
  have hδ' : R/(4*j) ≤ R := by
    apply (div_le_iff₀ (by positivity : 0 < 4*j)).mpr
    nlinarith
  rw [he₁] at hlo
  rw [he₂]
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Every lattice site on which an enlarged test can depend lies
between the inner radius R/(4j) and outer radius 3R. -/
theorem ring_support {a x z : X} {R j D : ℝ} {k : ℕ}
    (hR : 0 < R) (hj : 2 ≤ j)
    (hlo : R/(2*j) ≤ dist x a) (hhi : dist x a ≤ 2*R)
    (hk : D*k ≤ dist x a/4) (hz : dist z x ≤ D*k) :
    R/(4*j) ≤ dist z a ∧ dist z a ≤ 3*R := by
  have he : R/(2*j) = 2*(R/(4*j)) := by ring
  have hδ : 0 ≤ R/(4*j) := by positivity
  rw [he] at hlo
  have h₁ := dist_triangle z x a
  have h₂ := dist_triangle x z a
  rw [dist_comm x z] at h₂
  exact ⟨by linarith,by linarith⟩

/-- The next enlarged annulus, with the ratio 16j, is at least R
away from all previous supports with radius at most R. -/
theorem ring_separation {a x y : X} {R R' j : ℝ}
    (_hR : 0 < R) (hj : 2 ≤ j) (hratio : 16*j*R ≤ R')
    (hx : dist x a ≤ 3*R) (hy : R'/(4*j) ≤ dist y a) :
    R ≤ dist x y := by
  have h : 4*R ≤ R'/(4*j) := by
    apply (le_div_iff₀ (by positivity : 0<4*j)).mpr
    nlinarith
  have hh := dist_triangle y x a
  rw [dist_comm y x] at hh
  linarith

/-- A fixed geometric list in the allowed range from H8.
The number of its radii is strictly greater than L/(2 log(16j)). -/
theorem ring_radii (N L j : ℝ) (hN : 0 < N) (hL : 0 ≤ L) (hj : 2 ≤ j) :
    ∃ (n : ℕ) (r : ℕ → ℝ), L/(2*Real.log (16*j)) < n ∧
      (∀ k < n, N*Real.exp (-L) ≤ r k ∧ r k ≤ N*Real.exp (-L/2)) ∧
      (∀ k, r (k+1) = 16*j*r k) ∧
      ∀ k, 0 < r k := by
  have hbase : 1 < 16*j := by linarith
  have hlog : 0 < Real.log (16*j) := Real.log_pos hbase
  let n := ⌊L/(2*Real.log (16*j))⌋₊+1
  let r := fun k : ℕ => N*Real.exp (-L)*(16*j)^k
  refine ⟨n,r,?_,?_,?_,?_⟩
  · dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one _
  · intro k hk
    have hk' : (k:ℝ) ≤ L/(2*Real.log (16*j)) := by
      have hh : k ≤ ⌊L/(2*Real.log (16*j))⌋₊ := by dsimp [n] at hk; omega
      exact (Nat.cast_le (α := ℝ) |>.mpr hh).trans (Nat.floor_le (by positivity))
    have hlog' := (le_div_iff₀ (show 0 < 2*Real.log (16*j) by positivity)).mp hk'
    have he : (16*j)^k = Real.exp ((k:ℝ)*Real.log (16*j)) := by
      rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
    refine ⟨?_,?_⟩
    · dsimp [r]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbase.le)
    · dsimp [r]
      rw [he,mul_assoc,← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hN.le
  · intro k
    dsimp [r]
    rw [pow_succ]
    ring
  · intro k
    dsimp [r]
    positivity

end
end FiniteRange.Games
