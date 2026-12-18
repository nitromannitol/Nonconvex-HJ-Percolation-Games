import FiniteRange.Shared.HullStep
import FiniteRange.Shared.PeakScale
import FiniteRange.Shared.AllCenters

/-! HJ G5, deterministic consequences on a single good annulus. -/
open Set Metric Filter
open scoped RealInnerProductSpace
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d n : ℕ} {p y : Space d} {q : ℕ → Space d} {K L : Set (Space d)}
    {δ M P T b c C η r : ℝ} {S : Evolution d} {w : Space d → ℝ}

structure SphereWitness (S : Evolution d) (p : Space d) (K : Set (Space d))
    (δ M T c C η : ℝ) (y : Space d) (r : ℝ) (w : Space d → ℝ) : Prop where
  center : ‖y‖ ≤ M*T
  large : T^((1:ℝ)/2) ≤ r
  pos : 0 < r
  small : r < η*T/(4*C)
  lip : SpatialLipschitz (witnessCap p C) w
  bounds : ∀ z, plane p z ≤ w (y+z) ∧ w (y+z) ≤ plane p z + 4*C*‖z‖
  step : ∀ z h, ‖z‖ < η*T/(4*C) → 0 < h → h < η*T/(4*C) →
    S h w (y+z) ≤ w (y+z)-c*h
  sphere : ∀ z, ‖z‖ = r → ∀ x ∈ K, plane x z + 2*δ*r ≤ w (y+z)

theorem SphereWitness.bound (h : SphereWitness S p K δ M T c C η y r w) (hc : 1 ≤ C)
    (hd : 0 < δ) : ∀ x ∈ K, ‖x‖ < witnessCap p C := by
  intro x hx
  have hxp : ‖x-p‖ ≤ 4*C := by
    apply sphere_bound h.pos (by linarith)
    intro z hz
    have hu := (h.bounds z).2
    rw [hz] at hu
    change plane x z ≤ plane p z + _
    linarith [h.sphere z hz x hx,mul_pos hd h.pos]
  unfold witnessCap
  linarith [norm_le_norm_sub_add x p]

theorem witness_lipschitz (hw : SpatialLipschitz (4*C) (fun x => w x - plane p x)) :
    SpatialLipschitz (witnessCap p C) w := by
  intro x z
  rw [show w x - w z = (w x - plane p x - (w z - plane p z)) +
        (plane p x - plane p z) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (hw x z) (plane_lipschitz le_rfl x z)).trans ?_)
  unfold witnessCap
  linarith [norm_nonneg (x-z)]

variable {Ω : Type*} {F : Ω → Evolution d}

theorem sphere_witness (h : PlaneBounds F p c C M) (he : 0 < η) (hd : 0 < δ)
    (hgap : 4*δ ≤ 1/(8*M)*(c-b)/2)
    (hq : ∀ i ≤ n, ‖q i‖ ≤ witnessCap p C) (hs : SlopeList L p δ (witnessCap p C) q n)
    (Q : Finset (Space d)) (hmem : ∀ i ≤ n, q i ∈ Q) :
    ∀ᶠ T : ℝ in atTop, ∀ ω, c+η < affineDecrease (F ω) T 0 p →
      GoodAnnulus (affineField F) M (2^(n+1)) ((b+c)/2) Q T ω →
        ∃ y r w, SphereWitness (F ω) p (slopeBody (slopeHull q n) δ (witnessCap p C))
          δ M T c C η y r w := by
  let J : ℝ := 2^(n+1)
  have hJ : 1 ≤ J := one_le_pow₀ one_le_two
  have hJ' := zero_lt_one.trans_le hJ
  have hM := h.speed
  have hm := zero_lt_one.trans_le hM
  filter_upwards [eventually_gt_atTop 0,contact_radius (by linarith [h.constant] : 1 ≤ 4*C)
    he hJ] with T hT hr ω hh ha
  obtain ⟨y,hy,w,hl,hb,hstep⟩ := h.witness hT he hh
  have hy' : ‖y‖ ≤ M*T := by simpa using (mem_ball.mp hy).le
  obtain ⟨r,⟨hr₁,hr₂⟩,hg⟩ := ha y hy'
  have hr0 := (Real.rpow_pos_of_pos hT _).trans_le hr₁
  have hr' := hr r hr₂
  have hw := witness_lipschitz hl
  refine ⟨y,r,w,hy',hr₁,hr0,(le_mul_of_one_le_left hr0.le hJ).trans_lt hr',hw,hb,hstep,?_⟩
  have hhu := hull_step hr0 hJ' hM rfl hd hgap hq hs hw (fun z => (hb z).1)
    (h.add ω) (h.localOrder ω) (fun z hz hpos => hstep z _ (hz.trans_lt hr') (by positivity)
      ((mul_le_of_le_one_left hpos.le ((div_le_iff₀ (by positivity : 0 < 8*M)).mpr
        (by linarith))).trans_lt (hz.trans_lt hr')))
    (fun i hi => hg _ (hmem i hi))
  intro z hz x hx
  have hh' := body_margin (q := q) (z := z) (a := w (y+z)) hd (fun i hi =>
    hhu i hi z (Band.mono (j := n+1) (by simp [Band,J,hz]) hr0 (by omega))) hx
  rw [hz] at hh'
  exact hh'

end FiniteRange.HJ
