import FiniteRange.Games.Assembly.DiscreteHull
import FiniteRange.Games.Assembly.DiscreteRingGeometry

/-! H9 scale arithmetic for the H7 tests inside a successful H8 ring,
and the exterior support age. All hypotheses concern deterministic
scales supplied by the selection argument. -/
open Set Metric
namespace FiniteRange.Games
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- After the final narrowing of H7, the annulus is [s/H,Hs]. -/
theorem final_discrete_band {s H : ℝ} {n : ℕ} {z : E} (hH : 0 < H) :
    DiscreteBand s (2^(n+1)*H) (n+1) z ↔ s/H ≤ ‖z‖ ∧ ‖z‖ ≤ H*s := by
  have hpow : (0:ℝ) < 2^(n+1) := by positivity
  unfold DiscreteBand
  rw [mul_assoc,mul_assoc]
  constructor
  · rintro ⟨hl,hh⟩
    exact ⟨(div_le_iff₀ hH).mpr (by linarith [(le_of_mul_le_mul_left hl hpow)]),
      le_of_mul_le_mul_left hh hpow⟩
  · rintro ⟨hl,hh⟩
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [(div_le_iff₀ hH).mp hl]) hpow.le,
      mul_le_mul_of_nonneg_left hh hpow.le⟩

variable {X : Type*} [PseudoMetricSpace X]

/-- Let u=R/j and w=√j, so the H7 radius is s=w*u. A fixed outer
enlargement J and an O(u) shift of center leave every H7 test within
the original H8 annulus and at an eligible integer age. -/
theorem hull_ring_test {x y center : X} {u w J C D : ℝ}
    (hu : 1 ≤ u) (hJ : 1 ≤ J) (_hC : 0 ≤ C) (hD : 0 < D)
    (hw₁ : (2*C+64*D+2)*J ≤ w) (hw₂ : 2*J ≤ w) (hw₃ : 2*C ≤ w^2)
    (hcenter : dist center y ≤ C*u)
    (hr₁ : w*u/J ≤ dist x center) (hr₂ : dist x center ≤ J*(w*u)) :
    u ≤ dist x y ∧ dist x y ≤ w^2*u ∧
      u ≤ (⌊dist x center/(32*D)⌋₊:ℝ) ∧
      D*(⌊dist x center/(32*D)⌋₊:ℝ) ≤ dist x y/8 := by
  let r := dist x center
  let t := ⌊r/(32*D)⌋₊
  have hJ0 : 0 < J := by linarith
  have hw : 0 < w := by linarith
  have hru : (2*C+64*D+2)*u ≤ r := by
    have hh := (div_le_iff₀ hJ0).mp hr₁
    apply le_of_mul_le_mul_right _ hJ0
    nlinarith [mul_le_mul_of_nonneg_right hw₁ (show 0 ≤ u by linarith)]
  have hcenter' := dist_triangle x y center
  rw [dist_comm y center] at hcenter'
  have hxy := dist_triangle x center y
  have hDist : r-C*u ≤ dist x y := by linarith
  have hfloor : (t:ℝ) ≤ r/(32*D) := Nat.floor_le (by positivity)
  have hfloor' := Nat.lt_floor_add_one (r/(32*D))
  have hrD : 2*u ≤ r/(32*D) := (le_div_iff₀ (by positivity : 0 < 32*D)).mpr (by
    nlinarith [mul_nonneg _hC (show 0 ≤ u by linarith)])
  have htime : D*(t:ℝ) ≤ r/32 := by
    have hh := mul_le_mul_of_nonneg_left hfloor hD.le
    calc
      _ ≤ D*(r/(32*D)) := hh
      _ = _ := by field_simp
  have hupper₁ : J*(w*u) ≤ w^2*u/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hw₂ (mul_nonneg hw.le (show 0 ≤ u by linarith))]
  have hupper₂ : C*u ≤ w^2*u/2 := by
    nlinarith [mul_le_mul_of_nonneg_right hw₃ (show 0 ≤ u by linarith)]
  exact ⟨by nlinarith [mul_nonneg _hC (show 0 ≤ u by linarith)],
    by linarith,by change u ≤ (t:ℝ); linarith,by change D*(t:ℝ) ≤ _; nlinarith [mul_nonneg hD.le (show 0 ≤ u by linarith)]⟩

/-- The tangent comparison age belongs to the exterior test window. -/
theorem outer_test_scale {τ l T₀ R₀ K r : ℝ}
    (_hτ : 0 < τ) (_hl : 0 < l) (hsize : 2 ≤ τ*l) (hK : 0 ≤ K)
    (hT : T₀ ≤ τ*l/2) (hpos : r ≤ R₀+l) (hR : R₀+l ≤ K*(τ*l/2)) :
    T₀ ≤ (⌊τ*l⌋₊:ℝ) ∧ r ≤ K*(⌊τ*l⌋₊:ℝ) := by
  have hfloor := Nat.lt_floor_add_one (τ*l)
  have hh : τ*l/2 ≤ (⌊τ*l⌋₊:ℝ) := by linarith
  exact ⟨hT.trans hh,hpos.trans (hR.trans (mul_le_mul_of_nonneg_left hh hK))⟩

/-- The exponent separation used to ensure the shifted inner radius is
many exterior lower times. The positive constants a and j are chosen
before N. -/
theorem inner_radius_large {a N L R j : ℝ}
    (ha : 0 < a) (hN : 0 < N) (hj : 0 < j)
    (hR : N*Real.exp (-L) ≤ R) (hlarge : j*Real.sqrt j ≤ a*Real.exp L) :
    j*N*Real.exp (-2*L) ≤ a*(R/Real.sqrt j) := by
  have hj' : 0 < Real.sqrt j := Real.sqrt_pos.2 hj
  have hExp : Real.exp L*Real.exp (-2*L)=Real.exp (-L) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₁ := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ N*Real.exp (-2*L) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hR ha.le
  have he : a*(R/Real.sqrt j) = (a*R)/Real.sqrt j := by ring
  rw [he]
  apply (le_div_iff₀ hj').mpr
  calc
    _ = (j*Real.sqrt j)*(N*Real.exp (-2*L)) := by ring
    _ ≤ (a*Real.exp L)*(N*Real.exp (-2*L)) := h₁
    _ = a*(N*(Real.exp L*Real.exp (-2*L))) := by ring
    _ = a*(N*Real.exp (-L)) := by rw [hExp]
    _ ≤ a*R := h₂

end
end FiniteRange.Games
