import FiniteRange.Games.Affine

/-! ## H4–H5: the strict-height contact and deterministic splitting

Locality means heights can be represented as globally defined functions
with only their restriction to the contact ball relevant. The slope
difference is represented by the difference of the two affine potentials.
-/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

/-- The contact condition of equation e:base, including its strict cutoff
on the tested height and all admissible positive integer ages. -/
def IsContact (rule : Rule) (D : ℝ) (p q : X → ℝ) (v c R : ℝ) (y : X) (W : X → ℝ) : Prop :=
  W y = 0 ∧
    (∀ z, dist z y ≤ R → q z - p z - (q y - p y) - v * dist z y ≤ W z) ∧
    (∀ x (h : ℕ), 0 < h → dist x y + D * h ≤ R → W x < R →
      (G.S rule)^[h] (fun z => p z + W z) x ≤ p x + W x - c * h)

/-- Truncating the height above the outer radius preserves the contact.
The growth lower bound is required to lie below the cap; the strict cutoff
ensures the active height is unchanged at the test point. -/
theorem contact_cap (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (p q : X → ℝ) (v c R : ℝ) (y : X) (W : X → ℝ)
    (hR : 0 ≤ R)
    (hupper : ∀ z, dist z y ≤ R → q z - p z - (q y - p y) - v * dist z y ≤ R)
    (hc : G.IsContact rule D p q v c R y W) :
    G.IsContact rule D p q v c R y (fun z => min (W z) R) := by
  refine ⟨?_, ?_, ?_⟩
  · change min (W y) R = 0
    rw [hc.1, min_eq_left hR]
  · intro z hz
    exact le_min (hc.2.1 z hz) (hupper z hz)
  · intro x h hh hfit hx
    change min (W x) R < R at hx
    change (G.S rule)^[h] (fun z => p z + min (W z) R) x ≤
      p x + min (W x) R - c*h
    have hW : W x < R := by
      rcases le_total (W x) R with h | h
      · rwa [min_eq_left h] at hx
      · rw [min_eq_right h] at hx
        exact False.elim ((lt_irrefl R) hx)
    have hmono := G.S_iterate_local_le rule hD
      (f := fun z => p z + min (W z) R) (g := fun z => p z + W z) h x
      (fun z _ => add_le_add_right (min_le_left _ _) _)
    rw [min_eq_left hW.le]
    exact hmono.trans (hc.2.2 x h hh hfit hW)

/-- A contact at a larger radius is a contact at the smaller radius with
a larger cone slope. -/
theorem contact_restrict (rule : Rule) (D : ℝ) (p q : X → ℝ)
    {v V c r R : ℝ} (hv : V ≤ v) (hr : r ≤ R) (y : X) (W : X → ℝ)
    (hc : G.IsContact rule D p q V c R y W) :
    G.IsContact rule D p q v c r y W := by
  refine ⟨hc.1, ?_, ?_⟩
  · intro z hz
    have hcone := hc.2.1 z (hz.trans hr)
    have hmul := mul_le_mul_of_nonneg_right hv (dist_nonneg (x := z) (y := y))
    linarith
  · intro x h hh hfit hx
    exact hc.2.2 x h hh (hfit.trans hr) (hx.trans_le hr)

private theorem distance_penalty_le (z x y : X) (a : ℝ) :
    max (dist x y - a) 0 - max (dist z y - a) 0 ≤ dist x z := by
  have htri := dist_triangle x z y
  have hm : dist z y - a ≤ max (dist z y - a) 0 := le_max_left _ _
  have h0 : (0:ℝ) ≤ max (dist z y - a) 0 := le_max_right _ _
  have h : max (dist x y - a) 0 ≤ max (dist z y - a) 0 + dist x z := by
    apply max_le
    · linarith
    · exact add_nonneg h0 dist_nonneg
  linarith

/-- Deterministic two-contact splitting. Given the quantitative slack of
H5 and a minimizing height on the parent ball, either there is a horizon-k
value above c at the child scale, or a second child contact at distance
strictly greater than nine child radii. The first child keeps the original
center (by contact_restrict). -/
theorem contact_split (rule : Rule) {D : ℝ}
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (p q : X → ℝ) {v V c r R u : ℝ}
    (hr : 0 < r) (hrR : r < R) (hVv : V ≤ v) (hv : 0 ≤ v)
    (hu : 0 ≤ u) (huR : r + u*R < R)
    (hgap : 10*v*r < (v-V)*(R-r))
    (hlinear : ∀ x z, q x - p x - (q z - p z) ≤ u * dist x z)
    (k : ℕ) (hk : 0 < k) (hkr : D*k = r)
    (y : X) (W : X → ℝ)
    (hc : G.IsContact rule D p q V c R y W)
    (ball : Finset X) (hball : ∀ z, z ∈ ball ↔ dist z y ≤ R) :
    (∃ z, dist z y ≤ 9*r ∧ c * k ≤ (G.tilt q).total rule k z) ∨
      (∃ z, 9*r < dist z y ∧ dist z y < R-r ∧
        G.IsContact rule D p q v c r z (fun x => W x - W z)) := by
  let φ := fun z => W z - (q z-p z-(q y-p y)) + v * max (dist z y - 10*r) 0
  have hy : y ∈ ball := (hball y).2 (by simp; linarith)
  obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image ball φ ⟨y, hy⟩
  have hzy : dist z y ≤ R := (hball z).1 hz
  have hzero : φ y = 0 := by
    simp only [φ, hc.1, dist_self, sub_self, zero_sub]
    have hn : -(10*r) ≤ 0 := by linarith
    rw [max_eq_right hn]
    ring
  have hminzero : φ z ≤ 0 := (hmin y hy).trans_eq hzero
  have hcut : dist z y < R-r := by
    by_contra! hge
    have hcone := hc.2.1 z hzy
    have hpen : v * (dist z y-10*r) ≤ v * max (dist z y-10*r) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hv
    have hgrowth : (v-V)*(R-r) ≤ (v-V)*dist z y :=
      mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hVv)
    change W z - (q z-p z-(q y-p y)) + v * max (dist z y-10*r) 0 ≤ 0 at hminzero
    nlinarith
  have hWz : W z ≤ u*R := by
    have hpen : 0 ≤ v * max (dist z y-10*r) 0 :=
      mul_nonneg hv (le_max_right _ _)
    have hlin := hlinear z y
    have hu' := mul_le_mul_of_nonneg_left hzy hu
    change W z - (q z-p z-(q y-p y)) + v * max (dist z y-10*r) 0 ≤ 0 at hminzero
    linarith
  by_cases hnear : dist z y ≤ 9*r
  · left
    refine ⟨z, hnear, ?_⟩
    have hcompare : ∀ x, dist x z ≤ D*k →
        q x + (p z + W z - q z) ≤ p x + W x := by
      intro x hx
      have hxr : dist x y ≤ R := by linarith [dist_triangle x z y]
      have hpenx : max (dist x y - 10*r) 0 = 0 :=
        max_eq_right (by linarith [dist_triangle x z y])
      have hpenz : max (dist z y - 10*r) 0 = 0 := max_eq_right (by linarith)
      have hm := hmin x ((hball x).2 hxr)
      change W z - (q z-p z-(q y-p y)) + v * max (dist z y-10*r) 0 ≤
        W x - (q x-p x-(q y-p y)) + v * max (dist x y-10*r) 0 at hm
      rw [hpenx, hpenz, mul_zero, add_zero, add_zero] at hm
      linarith
    have hs := G.S_iterate_local_le rule hD
      (f := fun x => q x + (p z + W z - q z)) (g := fun x => p x + W x) k z hcompare
    rw [G.S_iterate_add_const, G.dual_iterate_affine] at hs
    have ht := hc.2.2 z k hk (by linarith) (by linarith)
    linarith
  · right
    refine ⟨z, lt_of_not_ge hnear, hcut, ?_⟩
    refine ⟨sub_self _, ?_, ?_⟩
    · intro x hx
      have hxy : dist x y ≤ R := by linarith [dist_triangle x z y]
      have hm := hmin x ((hball x).2 hxy)
      change W z - (q z-p z-(q y-p y)) + v * max (dist z y-10*r) 0 ≤
        W x - (q x-p x-(q y-p y)) + v * max (dist x y-10*r) 0 at hm
      have hp := mul_le_mul_of_nonneg_left (distance_penalty_le z x y (10*r)) hv
      linarith
    · intro x h hh hfit hx
      have hxy : dist x y + D*h ≤ R := by linarith [dist_triangle x z y]
      have hW : W x < R := by linarith
      have hp := hc.2.2 x h hh hxy hW
      have hfun : (fun z' => p z' + (W z' - W z)) =
          (fun z' => (p z' + W z') + -W z) := by
        funext z'
        ring
      rw [hfun, G.S_iterate_add_const]
      linarith

end Game
end
end FiniteRange.Games
