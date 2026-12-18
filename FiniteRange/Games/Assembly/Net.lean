import FiniteRange.Shared.Grid
import FiniteRange.Games.RandomField

/-! Covers on a single translate. The isometric image need not span
the entire ambient space and the representative centers belong to X. -/
open Set Metric
namespace FiniteRange.Games
open FiniteRange.Shared

variable {X : Type*} [MetricSpace X] {d : ℕ}

theorem lattice_net (ι : X → Space d) (hι : Isometry ι) (x : X)
    {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r) :
    ∃ F : Finset X, (∀ y ∈ F, dist y x ≤ R) ∧
      (F.card : ℝ) ≤ (2*R*((d:ℝ)+1)/r+1)^d ∧
      ∀ y, dist y x ≤ R → ∃ z ∈ F, dist y z ≤ r := by
  classical
  let f := fun y => ι y-ι x
  let S := f '' closedBall x R
  have hs : ∀ u ∈ S, ‖u‖ ≤ R := by
    rintro _ ⟨y,hy,rfl⟩
    unfold f
    rw [← dist_eq_norm,hι.dist_eq]
    exact hy
  have hd : 0 < (d:ℝ)+1 := by positivity
  obtain ⟨F,hF,hcard,hnet⟩ := euclidean_grid S hR (div_pos hr hd) hs
  have hrep (v : F) : ∃ u ∈ closedBall x R, f u = v.val := hF v v.property
  choose a ha he using hrep
  refine ⟨F.attach.image a,?_,?_,?_⟩
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact ha v
  · refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
    rw [Finset.card_attach]
    rwa [div_div_eq_mul_div] at hcard
  intro y hy
  obtain ⟨v,hv,hle⟩ := hnet (f y) ⟨y,hy,rfl⟩
  let z : F := ⟨v,hv⟩
  refine ⟨a z,Finset.mem_image.mpr ⟨z,Finset.mem_attach _ _,rfl⟩,?_⟩
  rw [mul_div_cancel₀ _ hd.ne',← show f (a z) = v from he z] at hle
  unfold f at hle
  rwa [dist_sub_right,hι.dist_eq] at hle

noncomputable def netConstant (d : ℕ) := (4*((d:ℝ)+1)+1)^d

theorem netConstant_one (d : ℕ) : 1 ≤ netConstant d :=
  one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])

theorem double_net (ι : X → Space d) (hι : Isometry ι) (x : X)
    {R r N : ℝ} (hr : 0 < r) (hN : 1 ≤ N) (hR : R = N*r) :
    ∃ F : Finset X, (F.card : ℝ) ≤ netConstant d * N^d ∧
      ∀ y, dist y x ≤ 2*R → ∃ z ∈ F, dist y z ≤ r := by
  have hp : 0 < N := zero_lt_one.trans_le hN
  subst R
  obtain ⟨F,_,hc,hf⟩ := lattice_net ι hι x (by positivity : 0 ≤ 2*(N*r)) hr
  refine ⟨F,hc.trans ?_,hf⟩
  unfold netConstant
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 2*(2*(N*r))*((d:ℝ)+1)/r=4*((d:ℝ)+1)*N by field_simp; ring]
  linarith

end FiniteRange.Games
