import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomial Euclidean nets. Representatives lie in the original set, so the
same estimate applies to a discrete set of permitted centers. -/
open Set
namespace FiniteRange.Shared

private theorem floor_gap {x y : ℝ} (hy : 0 ≤ y) (he : ⌊x⌋₊ = ⌊y⌋₊) : x - y < 1 := by
  have h := Nat.lt_floor_add_one x
  rw [he] at h
  linarith [Nat.floor_le hy]

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem grid_dist {x y : V} {R h : ℝ} (hh : 0 < h)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (he : ∀ i, ⌊(x i + R)/h⌋₊ = ⌊(y i + R)/h⌋₊) :
    dist x y ≤ (d+1 : ℝ) * h := by
  have hi : ∀ i, ‖(x-y) i‖ ≤ h := by
    intro i
    have hxi : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx
    have hyi : |y i| ≤ R := (PiLp.norm_apply_le y i).trans hy
    have h1 := floor_gap (div_nonneg (by linarith [(abs_le.mp hyi).1] : 0 ≤ y i + R) hh.le) (he i)
    have h2 := floor_gap (div_nonneg (by linarith [(abs_le.mp hxi).1] : 0 ≤ x i + R) hh.le)
      (he i).symm
    rw [← sub_div, div_lt_iff₀ hh] at h1 h2
    change |x i - y i| ≤ h
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin d, h^2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) _
    _ = d * h^2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (sq_nonneg _)

theorem euclidean_grid (S : Set V) {R h : ℝ} (hR : 0 ≤ R) (hh : 0 < h)
    (hs : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ s : Finset V, (∀ x ∈ s, x ∈ S) ∧ (s.card : ℝ) ≤ (2*R/h + 1)^d ∧
      ∀ x ∈ S, ∃ y ∈ s, dist x y ≤ (d+1 : ℝ) * h := by
  classical
  let m := ⌊2*R/h⌋₊ + 1
  have hb (x : S) (i : Fin d) : ⌊(x.val i + R)/h⌋₊ < m := by
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    refine div_le_div_of_nonneg_right ?_ hh.le
    have hxi : |x.val i| ≤ R := (PiLp.norm_apply_le x.val i).trans (hs x x.property)
    linarith [(abs_le.mp hxi).2]
  let code : S → Fin d → Fin m := fun x i => ⟨_,hb x i⟩
  let C := Set.range code
  have hc (c : C) : ∃ x : S, code x = c.val := c.property
  choose repr hr using hc
  let s := Finset.univ.image (fun c : C => (repr c).val)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact (repr c).property
  · have hcard : s.card ≤ m^d := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ]
      simpa [Fintype.card_fun] using Fintype.card_le_of_injective
        (Subtype.val : C → Fin d → Fin m) Subtype.val_injective
    have hm : (m : ℝ) ≤ 2*R/h+1 := by
      unfold m
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (by positivity)) _
    exact le_trans (by exact_mod_cast hcard : (s.card : ℝ) ≤ (m : ℝ)^d)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm d)
  intro x hx
  let c : C := ⟨code ⟨x,hx⟩, ⟨⟨x,hx⟩,rfl⟩⟩
  refine ⟨(repr c).val, Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,
    grid_dist hh (hs x hx) (hs _ (repr c).property) ?_⟩
  intro i
  exact congrArg Fin.val (congrFun (hr c).symm i)

end FiniteRange.Shared
