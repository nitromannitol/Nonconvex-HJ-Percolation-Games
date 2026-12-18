import FiniteRange.Games.Affine
import FiniteRange.Shared.SupportError

/-! H9: actual local game comparisons with shifted support functions. -/
open Set Metric FiniteRange.Shared
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Changing the support vertex by a bounded displacement costs at
most the radius of the body times that displacement. -/
theorem support_shift_le {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    {A : ℝ} (hA : ∀ q ∈ K, ‖q‖ ≤ A) (z z' : E) :
    supportValue K z' ≤ supportValue K z + A*‖z'-z‖ := by
  obtain ⟨q,hq,he⟩ := support_attained hK hn z'
  have h := inner_le_support hK hq z
  have ht := (real_inner_le_norm q (z'-z)).trans
    (mul_le_mul_of_nonneg_right (hA q hq) (norm_nonneg _))
  rw [inner_sub_right] at ht
  linarith

theorem support_radial_upper {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    {A : ℝ} (hA : ∀ q ∈ K, ‖q‖ ≤ A) (z : E) : supportValue K z ≤ A*‖z‖ := by
  obtain ⟨q,hq,he⟩ := support_attained hK hn z
  rw [he]
  exact (real_inner_le_norm q z).trans
    (mul_le_mul_of_nonneg_right (hA q hq) (norm_nonneg _))

namespace Game
variable {X I J : Type*} [PseudoMetricSpace X]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The outer branch comparison. A tangent support plane at x is an
actual affine terminal payoff. The local error over the reachable ball
is at most ε D t, so the exterior lower estimate gives strict descent. -/
theorem support_tangent_step (G : Game X I J) (rule : Rule)
    (pos : X → E) (hmetric : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p center vertex : E) {K : Set E} (hK : IsCompact K) (hn : K.Nonempty)
    {D η ε k₁ k₂ : ℝ} (hε : 0 ≤ ε) (hgap : k₁+ε*D ≤ k₂)
    (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (herror : ∀ z q : E, q ∈ K → supportValue K z = ⟪q,z⟫ →
      ∀ v : E, ‖v‖ ≤ η*‖z‖ →
        supportValue K (z+v) ≤ supportValue K z + ⟪q,v⟫ + ε*‖v‖)
    (x : X) (t : ℕ) (hx : pos x-vertex ≠ 0) (hsize : D*t ≤ η*‖pos x-vertex‖)
    (hlo : ∀ q ∈ frontier K,
      k₂*t ≤ (G.tilt (fun y => ⟪p+q,pos y⟫)).total rule t x) :
    (G.S rule)^[t] (fun y => ⟪p,pos y-center⟫ + supportValue K (pos y-vertex)) x + k₁*t ≤
      ⟪p,pos x-center⟫ + supportValue K (pos x-vertex) := by
  let g := fun y => ⟪p,pos y-center⟫ + supportValue K (pos y-vertex)
  obtain ⟨q,hq,hmax⟩ := support_attained hK hn (pos x-vertex)
  have hfront := support_frontier hK hq hx hmax
  let ell := fun y => ⟪p+q,pos y⟫
  have hcmp := G.S_iterate_local_le rule hmove (f := g)
    (g := fun y => ell y + (g x-ell x+ε*(D*t))) t x (by
    intro y hy
    rw [hmetric] at hy
    have hnorm : ‖pos y-pos x‖ ≤ D*t := by simpa only [norm_sub_rev] using hy
    have hh := herror (pos x-vertex) q hq hmax (pos y-pos x) (hnorm.trans hsize)
    rw [show pos x-vertex+(pos y-pos x)=pos y-vertex by abel,inner_sub_right] at hh
    dsimp [g,ell]
    simp only [inner_add_left,inner_sub_right]
    linarith [mul_le_mul_of_nonneg_left hnorm hε])
  rw [G.S_iterate_add_const,G.dual_iterate_affine rule ell] at hcmp
  have hlow := hlo q hfront
  change k₂*(t:ℝ) ≤ (G.tilt ell).total rule t x at hlow
  change (G.S rule)^[t] g x + k₁*t ≤ g x
  linarith [mul_le_mul_of_nonneg_right hgap (show (0:ℝ) ≤ t by positivity)]

/-- Escape in H9: hull lower bound and nonnegativity in the omitted
inner ball give precisely the As/H loss after finite propagation. -/
theorem hull_escape_test (G : Game X I J) (rule : Rule)
    (pos : X → E) (hmetric : ∀ x y, dist x y = ‖pos x-pos y‖)
    (p q : E) (W : X → ℝ) (x : X) {D A s H c : ℝ}
    (hD : 0 ≤ D) (hH : 0 < H) (hs : 2 ≤ s) (hA : 0 ≤ A)
    (hq : ‖q‖ ≤ A) (hW : ∀ y, 0 ≤ W y)
    (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hhull : ∀ y, s/H ≤ ‖pos y-pos x‖ → ‖pos y-pos x‖ ≤ D*s →
      ⟪q,pos y-pos x⟫ ≤ W y)
    (hcontact : (G.S rule)^[⌊s⌋₊] (fun y => ⟪p,pos y-pos x⟫+W y) x ≤ -c*(⌊s⌋₊:ℝ)) :
    c-2*A/H ≤ (G.tilt (fun y => ⟪p+q,pos y⟫)).average rule ⌊s⌋₊ x := by
  let t := ⌊s⌋₊
  let ell := fun y => ⟪p+q,pos y⟫
  have hts : (t:ℝ) ≤ s := Nat.floor_le (by linarith)
  have hts' : s/2 ≤ (t:ℝ) := by linarith [Nat.lt_floor_add_one s]
  have ht : 0 < (t:ℝ) := by linarith
  have hcmp := G.S_iterate_local_le rule hmove
    (f := fun y => ell y + (-ell x-A*s/H))
    (g := fun y => ⟪p,pos y-pos x⟫+W y) t x (by
      intro y hy
      rw [hmetric] at hy
      by_cases h : s/H ≤ ‖pos y-pos x‖
      · have hh := hhull y h (hy.trans (mul_le_mul_of_nonneg_left hts hD))
        rw [inner_sub_right] at hh
        dsimp [ell]
        simp only [inner_add_left,inner_sub_right]
        linarith [show 0 ≤ A*s/H by positivity]
      · have hh := (real_inner_le_norm q (pos y-pos x)).trans
          (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
        have hh' := mul_le_mul_of_nonneg_left (le_of_not_ge h) hA
        rw [inner_sub_right] at hh
        dsimp [ell]
        simp only [inner_add_left,inner_sub_right]
        have he : A*(s/H)=A*s/H := by ring
        rw [he] at hh'
        linarith [hW y])
  rw [G.S_iterate_add_const,G.dual_iterate_affine rule ell] at hcmp
  change c-2*A/H ≤ (G.tilt ell).total rule t x/(t:ℝ)
  apply (le_div_iff₀ ht).mpr
  have htloss := mul_le_mul_of_nonneg_left hts' (show 0 ≤ 2*A/H by positivity)
  have he : 2*A/H*(s/2)=A*s/H := by ring
  rw [he] at htloss
  linarith [hcontact]

end Game
end
end FiniteRange.Games
