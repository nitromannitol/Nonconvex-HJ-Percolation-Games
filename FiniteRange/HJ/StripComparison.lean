import FiniteRange.HJ.LocalizationComparison
import FiniteRange.HJ.DomainRestriction

noncomputable section

namespace FiniteRange.HJ

open Set

variable {d : ℕ}

def openStrip (d : ℕ) (T : ℝ) : Set (SpaceTime d) := Set.univ ×ˢ Set.Ioo 0 T

theorem isOpen_openStrip (d : ℕ) (T : ℝ) : IsOpen (openStrip d T) :=
  isOpen_univ.prod isOpen_Ioo

theorem boundedOpenCylinder_subset_strip (x : Space d) (R T : ℝ) :
    boundedOpenCylinder x R T ⊆ openStrip d T := fun _ h => ⟨Set.mem_univ _, h.2⟩

theorem boundedClosedCylinder_subset_strip (x : Space d) (R T : ℝ) :
    boundedClosedCylinder x R T ⊆ closedStrip d T := fun _ h => ⟨Set.mem_univ _, h.2⟩

theorem localization_continuous (δ η : ℝ) : Continuous (localization (d := d) δ η) := by
  unfold localization spatialGauge
  fun_prop

/-- Localized sub/supersolutions compare on the entire strip when their
difference decays by a positive multiple of the gauge. Pick a cylinder
large enough that lateral order is guaranteed by the decay. -/
theorem strip_order_from_decay {H : Hamiltonian d} {Q : Set (Space d)}
    (hH : UniformSpatialContinuityOn H Q) {T C δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {u w : SpaceTime d → ℝ}
    (hu : UpperSemicontinuousOn u (closedStrip d T))
    (hw : LowerSemicontinuousOn w (closedStrip d T))
    (hsub : IsSubsolution H (openStrip d T) u)
    (hsup : IsSupersolution H (openStrip d T) w)
    (hbase : ∀ x, u (x, 0) ≤ w (x, 0))
    (hdecay : ∀ z ∈ closedStrip d T, u z - w z ≤ C - δ * spatialGauge z.1)
    (hmomentum : UpperTestMomentum u (openStrip d T) Q ∨
      LowerTestMomentum w (openStrip d T) Q) :
    ∀ z ∈ closedStrip d T, z.2 < T → u z ≤ w z := by
  intro z hz ht
  let R := max (‖z.1‖ + 1) (C / δ + 1)
  have hzR : ‖z.1‖ ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hR : C ≤ δ * R := by
    have hh : C / δ ≤ R :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have := (div_le_iff₀ hδ).mp hh
    linarith
  have ho : IsOpen (boundedOpenCylinder (0 : Space d) R T) :=
    Metric.isOpen_ball.prod isOpen_Ioo
  have hs := boundedOpenCylinder_subset_strip (0 : Space d) R T
  have hc := boundedClosedCylinder_subset_strip (0 : Space d) R T
  have hm : UpperTestMomentum u (boundedOpenCylinder 0 R T) Q ∨
      LowerTestMomentum w (boundedOpenCylinder 0 R T) Q :=
    hmomentum.elim
      (fun h => Or.inl (fun z hz => h z (hs hz)))
      (fun h => Or.inr (fun z hz => h z (hs hz)))
  apply bounded_cylinder_comparison_before_top_on H Q hH 0 R T hT u w
    (hu.mono hc) (hw.mono hc) (subsolution_restrict_open hsub ho hs)
    (supersolution_restrict_open hsup ho hs) (fun x _ => hbase x) _ hm z
    ⟨by simpa [Metric.mem_closedBall] using hzR, hz.2⟩ ht
  intro y hy s hs'
  have hb := hdecay (y, s) ⟨Set.mem_univ _, hs'⟩
  have hyR : ‖y‖ = R := by simpa using hy
  have hle := mul_le_mul_of_nonneg_left (norm_le_spatialGauge y) hδ.le
  rw [hyR] at hle
  change u (y, s) - w (y, s) ≤ C - δ * spatialGauge y at hb
  linarith

/-- Small penalties can be chosen so that a hypothesized positive gap at
a fixed point remains positive after localization. -/
theorem localization_small {T g δ₀ : ℝ} (hT : 0 ≤ T) (hg : 0 < g) (hδ₀ : 0 < δ₀)
    (z : SpaceTime d) (_ht0 : 0 ≤ z.2) (htT : z.2 ≤ T) :
    ∃ δ > 0, δ ≤ δ₀ ∧ localization δ (g / (4 * (T + 1))) z < g := by
  have hgauge := spatialGauge_pos z.1
  let δ := min δ₀ (g / (4 * (spatialGauge z.1 + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  have hδ' : δ ≤ g / (4 * (spatialGauge z.1 + 1)) := min_le_right _ _
  have hsp : δ * spatialGauge z.1 ≤ g / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * (spatialGauge z.1 + 1) by positivity)).mp hδ'
    nlinarith
  have ht : (g / (4 * (T + 1))) * z.2 ≤ g / 4 := by
    have hden : 0 < 4 * (T + 1) := by positivity
    calc
      _ ≤ (g / (4 * (T + 1))) * (T + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hg.le hden.le)
      _ = _ := by field_simp
  unfold localization
  linarith

/-- The semicontinuous comparison statements below give order before the
terminal time. For continuous solutions this extends to the entire strip. -/
theorem strip_order_through_top {T : ℝ} (hT : 0 < T)
    {u w : SpaceTime d → ℝ} (hu : ContinuousOn u (closedStrip d T))
    (hw : ContinuousOn w (closedStrip d T))
    (hord : ∀ z ∈ closedStrip d T, z.2 < T → u z ≤ w z) :
    ∀ z ∈ closedStrip d T, u z ≤ w z :=
  cylinder_product_order_through_top Set.univ hT hu hw hord

/-- D1 for globally uniform spatial and momentum continuity. The common
diagonal growth bound follows from the manuscript's assumed two-point
strip bound. Upper/lower semicontinuity is enough before the top. -/
theorem strip_comparison_global {H : Hamiltonian d}
    (hHx : UniformSpatialContinuityOn H Set.univ)
    (hHp : UniformMomentumContinuityOn H Set.univ) {T C : ℝ} (hT : 0 < T)
    {u w : SpaceTime d → ℝ}
    (hu : UpperSemicontinuousOn u (closedStrip d T))
    (hw : LowerSemicontinuousOn w (closedStrip d T))
    (hsub : IsSubsolution H (openStrip d T) u)
    (hsup : IsSupersolution H (openStrip d T) w)
    (hbase : ∀ x, u (x, 0) ≤ w (x, 0))
    (hgrowth : ∀ z ∈ closedStrip d T, u z - w z ≤ C) :
    ∀ z ∈ closedStrip d T, z.2 < T → u z ≤ w z := by
  intro z hz ht
  by_contra! hbad
  let gap := u z - w z
  have hgap : 0 < gap := sub_pos.mpr hbad
  let η := gap / (4 * (T + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ₀, hδ₀, hshift⟩ := localized_supersolution_global hHp
    (isOpen_openStrip d T) hsup hη
  obtain ⟨δ, hδ, hδb, hsmall⟩ := localization_small hT.le hgap hδ₀ z hz.2.1 hz.2.2
  let v : SpaceTime d → ℝ := fun a => w a + localization δ η a
  have hv : IsSupersolution H (openStrip d T) v := hshift δ hδ.le hδb
  have hsemi := hw.add (localization_continuous (d := d) δ η).continuousOn.lowerSemicontinuousOn
  change LowerSemicontinuousOn v (closedStrip d T) at hsemi
  have hbasev : ∀ x, u (x,0) ≤ v (x,0) := by
    intro x
    have hh := hbase x
    change u (x,0) ≤ w (x,0) + (δ * spatialGauge x + η * 0)
    nlinarith [mul_nonneg hδ.le (spatialGauge_pos x).le]
  have hdecay : ∀ a ∈ closedStrip d T, u a - v a ≤ C - δ * spatialGauge a.1 := by
    intro a ha
    have hh := hgrowth a ha
    change u a - (w a + (δ * spatialGauge a.1 + η * a.2)) ≤ _
    have ht0 : 0 ≤ a.2 := ha.2.1
    nlinarith [mul_nonneg hη.le ht0]
  have hcomp := strip_order_from_decay hHx hT hδ hu hsemi hsub hv hbasev hdecay
    (Or.inl (fun _ _ _ _ _ _ _ => Set.mem_univ _)) z hz ht
  change u z ≤ w z + localization δ η z at hcomp
  change localization δ η z < gap at hsmall
  dsimp [gap] at hsmall
  linarith

/-- The localized function remains spatially (L+1)-Lipschitz on time
slices when its starting bound is L and δ≤1. -/
theorem localized_slice_lipschitz_add {w : SpaceTime d → ℝ} {L δ η t : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : SpatialLipschitz L (fun x => w (x,t))) :
    SpatialLipschitz (L + 1) (fun x => w (x,t) + localization δ η (x,t)) := by
  intro x y
  rw [show w (x,t) + localization δ η (x,t) -
    (w (y,t) + localization δ η (y,t)) =
      (w (x,t) - w (y,t)) + (localization δ η (x,t) - localization δ η (y,t)) by ring]
  calc
    _ ≤ |w (x,t) - w (y,t)| + |localization δ η (x,t) - localization δ η (y,t)| := abs_add_le _ _
    _ ≤ L * ‖x-y‖ + δ * ‖x-y‖ := add_le_add (hw x y)
      (localization_slice_lipschitz hδ η t x y)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hδ1 (norm_nonneg (x-y))]

theorem localized_slice_lipschitz_sub {w : SpaceTime d → ℝ} {L δ η t : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hw : SpatialLipschitz L (fun x => w (x,t))) :
    SpatialLipschitz (L + 1) (fun x => w (x,t) - localization δ η (x,t)) := by
  intro x y
  rw [show w (x,t) - localization δ η (x,t) -
    (w (y,t) - localization δ η (y,t)) =
      (w (x,t) - w (y,t)) - (localization δ η (x,t) - localization δ η (y,t)) by ring]
  calc
    _ ≤ |w (x,t) - w (y,t)| + |localization δ η (x,t) - localization δ η (y,t)| := abs_sub _ _
    _ ≤ L * ‖x-y‖ + δ * ‖x-y‖ := add_le_add (hw x y)
      (localization_slice_lipschitz hδ η t x y)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hδ1 (norm_nonneg (x-y))]

/-- D1 with local momentum continuity and a spatially Lipschitz
supersolution, as used in the coercive problem. -/
theorem strip_comparison_lipschitz_super {H : Hamiltonian d} {L : ℝ}
    (hL : 0 ≤ L) (hHx : UniformSpatialContinuityOn H {p | ‖p‖ ≤ L + 1})
    (hHp : UniformMomentumContinuityOn H {p | ‖p‖ ≤ L + 1}) {T C : ℝ} (hT : 0 < T)
    {u w : SpaceTime d → ℝ}
    (hu : UpperSemicontinuousOn u (closedStrip d T))
    (hw : LowerSemicontinuousOn w (closedStrip d T))
    (hsub : IsSubsolution H (openStrip d T) u)
    (hsup : IsSupersolution H (openStrip d T) w)
    (hLip : ∀ z ∈ openStrip d T, SpatialLipschitz L (fun x => w (x,z.2)))
    (hbase : ∀ x, u (x, 0) ≤ w (x, 0))
    (hgrowth : ∀ z ∈ closedStrip d T, u z - w z ≤ C) :
    ∀ z ∈ closedStrip d T, z.2 < T → u z ≤ w z := by
  intro z hz ht
  by_contra! hbad
  let gap := u z - w z
  have hgap : 0 < gap := sub_pos.mpr hbad
  let η := gap / (4 * (T + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ₀, hδ₀, hδ1, hshift⟩ := localized_supersolution_lipschitz hL hHp
    (isOpen_openStrip d T) hsup hLip hη
  obtain ⟨δ, hδ, hδb, hsmall⟩ := localization_small hT.le hgap hδ₀ z hz.2.1 hz.2.2
  let v : SpaceTime d → ℝ := fun a => w a + localization δ η a
  have hv : IsSupersolution H (openStrip d T) v := hshift δ hδ.le hδb
  have hsemi := hw.add (localization_continuous (d := d) δ η).continuousOn.lowerSemicontinuousOn
  change LowerSemicontinuousOn v (closedStrip d T) at hsemi
  have hbasev : ∀ x, u (x,0) ≤ v (x,0) := by
    intro x
    have hh := hbase x
    change u (x,0) ≤ w (x,0) + (δ * spatialGauge x + η * 0)
    nlinarith [mul_nonneg hδ.le (spatialGauge_pos x).le]
  have hdecay : ∀ a ∈ closedStrip d T, u a - v a ≤ C - δ * spatialGauge a.1 := by
    intro a ha
    have hh := hgrowth a ha
    change u a - (w a + (δ * spatialGauge a.1 + η * a.2)) ≤ _
    have ht0 : 0 ≤ a.2 := ha.2.1
    nlinarith [mul_nonneg hη.le ht0]
  have hlip : ∀ a ∈ openStrip d T, SpatialLipschitz (L+1) (fun x => v (x,a.2)) :=
    fun a ha => localized_slice_lipschitz_add hδ.le (hδb.trans hδ1) (hLip a ha)
  have hm := lowerTestMomentum_of_lipschitz (show 0 ≤ L+1 by linarith) hlip
  have hcomp := strip_order_from_decay hHx hT hδ hu hsemi hsub hv hbasev hdecay
    (Or.inr hm) z hz ht
  change u z ≤ w z + localization δ η z at hcomp
  change localization δ η z < gap at hsmall
  dsimp [gap] at hsmall
  linarith

/-- D1 with local momentum continuity and a spatially Lipschitz
subsolution. Both variants preserve the precise semicontinuous hypotheses. -/
theorem strip_comparison_lipschitz_sub {H : Hamiltonian d} {L : ℝ}
    (hL : 0 ≤ L) (hHx : UniformSpatialContinuityOn H {p | ‖p‖ ≤ L + 1})
    (hHp : UniformMomentumContinuityOn H {p | ‖p‖ ≤ L + 1}) {T C : ℝ} (hT : 0 < T)
    {u w : SpaceTime d → ℝ}
    (hu : UpperSemicontinuousOn u (closedStrip d T))
    (hw : LowerSemicontinuousOn w (closedStrip d T))
    (hsub : IsSubsolution H (openStrip d T) u)
    (hsup : IsSupersolution H (openStrip d T) w)
    (hLip : ∀ z ∈ openStrip d T, SpatialLipschitz L (fun x => u (x,z.2)))
    (hbase : ∀ x, u (x, 0) ≤ w (x, 0))
    (hgrowth : ∀ z ∈ closedStrip d T, u z - w z ≤ C) :
    ∀ z ∈ closedStrip d T, z.2 < T → u z ≤ w z := by
  intro z hz ht
  by_contra! hbad
  let gap := u z - w z
  have hgap : 0 < gap := sub_pos.mpr hbad
  let η := gap / (4 * (T + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ₀, hδ₀, hδ1, hshift⟩ := localized_subsolution_lipschitz hL hHp
    (isOpen_openStrip d T) hsub hLip hη
  obtain ⟨δ, hδ, hδb, hsmall⟩ := localization_small hT.le hgap hδ₀ z hz.2.1 hz.2.2
  let v : SpaceTime d → ℝ := fun a => u a - localization δ η a
  have hv : IsSubsolution H (openStrip d T) v := hshift δ hδ.le hδb
  have hsemi' := hu.add (localization_continuous (d := d) δ η).neg.continuousOn.upperSemicontinuousOn
  change UpperSemicontinuousOn (fun a => u a + -localization δ η a) (closedStrip d T) at hsemi'
  have hsemi : UpperSemicontinuousOn v (closedStrip d T) := by
    simpa only [v, sub_eq_add_neg] using hsemi'
  have hbasev : ∀ x, v (x,0) ≤ w (x,0) := by
    intro x
    have hh := hbase x
    change u (x,0) - (δ * spatialGauge x + η * 0) ≤ w (x,0)
    nlinarith [mul_nonneg hδ.le (spatialGauge_pos x).le]
  have hdecay : ∀ a ∈ closedStrip d T, v a - w a ≤ C - δ * spatialGauge a.1 := by
    intro a ha
    have hh := hgrowth a ha
    change u a - (δ * spatialGauge a.1 + η * a.2) - w a ≤ _
    have ht0 : 0 ≤ a.2 := ha.2.1
    nlinarith [mul_nonneg hη.le ht0]
  have hlip : ∀ a ∈ openStrip d T, SpatialLipschitz (L+1) (fun x => v (x,a.2)) :=
    fun a ha => localized_slice_lipschitz_sub hδ.le (hδb.trans hδ1) (hLip a ha)
  have hm := upperTestMomentum_of_lipschitz (show 0 ≤ L+1 by linarith) hlip
  have hcomp := strip_order_from_decay hHx hT hδ hsemi hw hv hsup hbasev hdecay
    (Or.inl hm) z hz ht
  change u z - localization δ η z ≤ w z at hcomp
  change localization δ η z < gap at hsmall
  dsimp [gap] at hsmall
  linarith

end FiniteRange.HJ
