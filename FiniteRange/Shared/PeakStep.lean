import FiniteRange.Shared.ContactThreshold
import FiniteRange.Shared.SupportError

/-! The two alternatives at a positive maximum in HJ G6. -/
open Set Metric
namespace FiniteRange.HJ
open FiniteRange.Shared
noncomputable section

variable {d : ℕ} {p x y : Space d} {K : Set (Space d)} {S : Evolution d}
    {k M P s t A r D c ε : ℝ} {w : Space d → ℝ}

def drifted (S : Evolution d) (p y : Space d) (k s : ℝ) (x : Space d) :=
  S s (plane p) x - plane p y + k*s

theorem drifted_step (ht : 0 < t) (hs : t ≤ s)
    (hP : 0 ≤ P) (hadd : AddsConstants S)
    (hsemi : IsEvolutionSemigroup S) (hloc : LocalOrder S P M)
    (hsp : SpatialLipschitz P (S (s-t) (plane p))) (hw : SpatialLipschitz P w)
    (hcmp : ∀ z ∈ closedBall x (M*t), drifted S p y k (s-t) z ≤ w z + A) :
    drifted S p y k s x ≤ S t w x + A + k*t := by
  have h := hloc _ _ hsp (spatialLipschitz_add_const hw (A + plane p y - k*(s-t))) t ht x
    (fun z hz => by have hh := hcmp z hz; unfold drifted at hh; linarith)
  rw [hadd t ht.le _ (spatialLipschitz_uniformContinuous hP hw),
    hsemi.2 _ _ (sub_nonneg.mpr hs) ht.le _ (spatialLipschitz_uniformContinuous
      (norm_nonneg p) (plane_lipschitz le_rfl)),sub_add_cancel] at h
  unfold drifted
  change S s (plane p) x ≤ S t w x + _ at h
  linarith

theorem exclude_inner_peak (hs : 0 < s) (hM : 1 ≤ M) (hP : 0 ≤ P)
    (hadd : AddsConstants S) (hsemi : IsEvolutionSemigroup S) (hloc : LocalOrder S P M)
    (hsp : ∀ t ≥ 0, SpatialLipschitz P (S t (plane p))) (hw : SpatialLipschitz P w)
    (hx : ‖x-y‖ < r) (hr : r < D) (hk : k < c)
    (hstep : ∀ z h, ‖z‖ < D → 0 < h → h < D → S h w (y+z) ≤ w (y+z)-c*h)
    (hcmp : ∀ t ∈ Icc 0 s, ∀ z ∈ closedBall y r, drifted S p y k t z ≤ w z + A) :
    drifted S p y k s x < w x + A := by
  have hm := zero_lt_one.trans_le hM
  let t := min (s/2) ((r-‖x-y‖)/M/2)
  have ht : 0 < t := lt_min (half_pos hs) (half_pos (div_pos (sub_pos.mpr hx) hm))
  have hts : t ≤ s := (min_le_left _ _).trans (half_le_self hs.le)
  have hsml : M*t < r-‖x-y‖ :=
    (lt_div_iff₀' hm).mp ((min_le_right _ _).trans_lt
      (half_lt_self (div_pos (sub_pos.mpr hx) hm)))
  have htD : t < D := by
    linarith [le_mul_of_one_le_left ht.le hM,norm_nonneg (x-y)]
  have hw' := hstep (x-y) t (hx.trans hr) ht htD
  rw [show y+(x-y) = x by abel] at hw'
  have h := drifted_step (A := A) (x := x) (y := y) (k := k) ht hts hP hadd hsemi hloc
    (hsp _ (sub_nonneg.mpr hts)) hw (fun z hz => by
      apply hcmp (s-t) ⟨sub_nonneg.mpr hts,sub_le_self _ ht.le⟩ z
      rw [mem_closedBall]
      have hh := dist_triangle z x y
      rw [dist_eq_norm x y] at hh
      linarith [mem_closedBall.mp hz])
  linarith [mul_lt_mul_of_pos_right hk ht]

theorem support_peak {q : Space d}
    (ht : 0 < t) (hs : t ≤ s) (hadd : AddsConstants S)
    (hsemi : IsEvolutionSemigroup S) (hloc : LocalOrder S P M)
    (hsp : SpatialLipschitz P (S (s-t) (plane p))) (hq : ‖q‖ ≤ P)
    (hsup : ∀ v, ‖v‖ ≤ M*t → supportValue K (x-y+v) ≤
      supportValue K (x-y) + plane q v + ε*t)
    (he : drifted S p y k s x = supportValue K (x-y) + A)
    (hcmp : ∀ z, drifted S p y k (s-t) z ≤ supportValue K (z-y)+A) :
    affineDecrease S t x q ≤ k+ε := by
  have h := drifted_step (x := x) (y := y) (k := k)
    (A := supportValue K (x-y) + A - plane q x + ε*t) ht hs
    ((norm_nonneg q).trans hq) hadd hsemi hloc hsp (plane_lipschitz hq) (fun z hz => by
      have hh := hsup (z-x) (by rwa [← dist_eq_norm,← mem_closedBall])
      rw [show x-y+(z-x) = z-y by abel,← plane_sub] at hh
      linarith [hcmp z])
  exact le_of_mul_le_mul_left (by linarith [recover_plane_evolution S ht x q]) ht

end
end FiniteRange.HJ
