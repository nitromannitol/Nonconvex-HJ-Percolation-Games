import FiniteRange.Games.LineRunningMin
import Mathlib.Data.Int.Interval

/-! L3. A marked root in the positive m-progression can be moved to zero
using the finite cost along that progression. The left half-line estimate
survives uniformly in the discount rate or horizon index. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section

variable {m : ℤ}

/-- Telescoping the same one-sided cost along finitely many m-steps. -/
theorem line_cost_chain (F K : ℤ → ℝ)
    (hcost : ∀ x, F x ≤ F (x+m)+K x) (x : ℤ) (n : ℕ) :
    F x ≤ F (x+(n:ℤ)*m)+∑ i ∈ Finset.range n, K (x+(i:ℤ)*m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc x]
    linarith [hcost (x+(n:ℤ)*m)]

/-- The low normalized value and the linear lower bound on centered
differences at the marked point transfer to zero. The same K works for
every index, and the normalized cost vanishes when rates tend to zero. -/
theorem line_marked_root (F : ℕ → ℤ → ℝ) (K : ℤ → ℝ) (r : ℕ → ℝ)
    {a η ε : ℝ} (hη : 0 < η) (hε : 0 ≤ ε) (hm : 0 < m)
    (hK : ∀ x, 0 ≤ K x) (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hcost : ∀ j x, F j x ≤ F j (x+m)+K x) (k : ℕ)
    (hlow : ∀ j, r j*F j ((k:ℤ)*m) ≤ a-4*η)
    (hleft : ∀ j z, z ≤ (k:ℤ)*m →
      F j z-F j ((k:ℤ)*m) ≥ -ε*((k:ℝ)*m-z)) :
    (∀ᶠ j in atTop, r j*F j 0 < a-3*η) ∧
    (∃ C₀ ≥ (0:ℝ), ∀ j (z : ℤ), z ≤ 0 → -C₀-ε*|(z:ℝ)| ≤ F j z-F j 0) ∧
    ∀ z : ℤ, ∃ C : ℝ, ∀ j, -C ≤ F j z-F j 0 := by
  let y := (k:ℤ)*m
  let B := ∑ i ∈ Finset.range k, K ((i:ℤ)*m)
  have hy : 0 ≤ y := mul_nonneg (by positivity) hm.le
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => hK _
  have hroot (j : ℕ) : F j 0 ≤ F j y+B := by
    simpa [y,B] using line_cost_chain (F j) K (hcost j) 0 k
  let C₀ := B+ε*((y:ℤ):ℝ)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hl (j : ℕ) (z : ℤ) (hz : z ≤ 0) : -C₀-ε*|(z:ℝ)| ≤ F j z-F j 0 := by
    have hh := hleft j z (hz.trans hy)
    rw [abs_of_nonpos (by exact_mod_cast hz)]
    dsimp [C₀,y] at ⊢
    push_cast
    have hh' := hroot j
    dsimp [y] at hh'
    linarith
  refine ⟨?_,⟨C₀,hC₀,hl⟩,?_⟩
  · have ht : Tendsto (fun j => r j*B) atTop (𝓝 0) := by simpa using hr0.mul_const B
    filter_upwards [(tendsto_order.mp ht).2 η hη] with j hj
    have hh := mul_le_mul_of_nonneg_left (hroot j) (hr j).le
    have hlow' := hlow j
    change r j*F j y ≤ _ at hlow'
    linarith
  · intro z
    let n := z.natAbs+1
    let x := z-(n:ℤ)*m
    have hx : x ≤ 0 := by
      dsimp [x,n]
      have h₁ : 1 ≤ m := hm
      have h₂ := le_abs_self z
      push_cast
      nlinarith [mul_nonneg (abs_nonneg z) (show 0 ≤ m-1 by omega)]
    let C := C₀+ε*|(x:ℝ)|+∑ i ∈ Finset.range n, K (x+(i:ℤ)*m)
    refine ⟨C,fun j => ?_⟩
    have hh := line_cost_chain (F j) K (hcost j) x n
    rw [show x+(n:ℤ)*m=z by dsimp [x]; ring] at hh
    dsimp [C]
    linarith [hl j x hx]

end
end FiniteRange.Games
