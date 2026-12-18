import FiniteRange.HJ.DoublingTests
import FiniteRange.HJ.DomainRestriction
import FiniteRange.HJ.TestBounds
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

/-- Uniform spatial continuity over all momentum values. This is implied
by the globally uniformly continuous Hamiltonian of C1. -/
def UniformSpatialContinuity (H : Hamiltonian d) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p x y,
    ‖x - y‖ < δ → |H p x - H p y| ≤ η

theorem quadraticPenalty_comm (ε : ℝ) (z y : SpaceTime d) :
    quadraticPenalty ε y z = quadraticPenalty ε z y := by
  unfold quadraticPenalty
  rw [norm_sub_rev z.1 y.1, ← neg_sub y.2 z.2, neg_sq]

theorem quadraticPenalty_nonneg {ε : ℝ} (hε : 0 < ε) (y z : SpaceTime d) :
    0 ≤ quadraticPenalty ε y z := by
  unfold quadraticPenalty
  positivity

theorem topPenalty_nonneg {α T : ℝ} {z : SpaceTime d} (hα : 0 ≤ α) (hz : z.2 < T) :
    0 ≤ topPenalty α T z := by
  exact div_nonneg hα (sub_nonneg.mpr hz.le)

/-- Order on every time before the top extends through the top in the
continuous solution class. -/
theorem cylinder_product_order_through_top (Q : Set (Space d)) {T : ℝ} (hT : 0 < T)
    {u w : SpaceTime d → ℝ} (hu : ContinuousOn u ((Q ×ˢ Icc 0 T)))
    (hw : ContinuousOn w ((Q ×ˢ Icc 0 T)))
    (hord : ∀ z ∈ (Q ×ˢ Icc 0 T), z.2 < T → u z ≤ w z) :
    ∀ z ∈ (Q ×ˢ Icc 0 T), u z ≤ w z := by
  intro z hz
  by_cases ht : z.2 < T
  · exact hord z hz ht
  have ht' : z.2 = T := le_antisymm hz.2.2 (le_of_not_gt ht)
  have hcentral : ∀ᶠ t in 𝓝[<] T,
      (z.1, t) ∈ (Q ×ˢ Icc 0 T) ∧ t < T := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
      self_mem_nhdsWithin] with t ht0 htT
    exact ⟨⟨hz.1, ht0.le, htT.le⟩, htT⟩
  have hmap : Tendsto (fun t : ℝ => (z.1, t)) (𝓝[<] T) (𝓝[(Q ×ˢ Icc 0 T)] z) := by
    have hz' : (z.1, T) = z := Prod.ext rfl ht'.symm
    rw [← hz']
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds,
      hcentral.mono fun _ hh => hh.1⟩
  exact le_of_tendsto_of_tendsto ((hu z hz).tendsto.comp hmap)
    ((hw z hz).tendsto.comp hmap)
    (hcentral.mono fun t hh => hord (z.1, t) hh.1 hh.2)

theorem cylinder_order_through_top {x : Space d} {T : ℝ} (hT : 0 < T)
    {u w : SpaceTime d → ℝ} (hu : ContinuousOn u (closedCylinder x T))
    (hw : ContinuousOn w (closedCylinder x T))
    (hord : ∀ z ∈ closedCylinder x T, z.2 < T → u z ≤ w z) :
    ∀ z ∈ closedCylinder x T, u z ≤ w z :=
  cylinder_product_order_through_top (Metric.closedBall x T) hT hu hw hord

/-- Compactness excludes doubled contacts near the boundary once the two
points approach one another. This proof uses only upper/lower
semicontinuity, via the compact positive-overlevel set of the difference. -/
theorem compact_boundary_gap {E : Type*} [MetricSpace E] {K B : Set E}
    (hK : IsCompact K) (hB : IsClosed B) {u w : E → ℝ}
    (husc : UpperSemicontinuousOn (fun a : E × E => u a.1 - w a.2) (K ×ˢ K))
    {ζ : ℝ} (hζ : 0 < ζ) (horder : ∀ x ∈ K, x ∈ B → u x ≤ w x) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → ζ ≤ u x - w y →
      x ∉ B ∧ y ∉ B := by
  let F : E × E → ℝ := fun a => u a.1 - w a.2
  let C := ((K ×ˢ K) ∩ F ⁻¹' Ici ζ) ∩
    (Prod.fst ⁻¹' B ∪ Prod.snd ⁻¹' B)
  have hC : IsCompact C :=
    (husc.isCompact_inter_preimage_Ici (hK.prod hK) ζ).inter_right
      ((hB.preimage continuous_fst).union (hB.preimage continuous_snd))
  by_cases hnon : C.Nonempty
  · obtain ⟨p, hp, hpmin⟩ := hC.exists_isMinOn hnon
      ((continuous_fst.dist continuous_snd).continuousOn :
        ContinuousOn (fun a : E × E => dist a.1 a.2) C)
    have hpos : 0 < dist p.1 p.2 := by
      by_contra! hle
      have heq : p.1 = p.2 := dist_eq_zero.mp (le_antisymm hle dist_nonneg)
      have hpb : p.1 ∈ B := hp.2.elim id (fun h => heq.symm ▸ h)
      have hord := horder p.1 hp.1.1.1 hpb
      have hF : ζ ≤ u p.1 - w p.2 := hp.1.2
      rw [← heq] at hF
      linarith
    refine ⟨dist p.1 p.2, hpos, ?_⟩
    intro x hx y hy hdist hf
    by_contra! hbad
    have hb : x ∈ B ∨ y ∈ B := by
      by_cases hxb : x ∈ B
      · exact Or.inl hxb
      · exact Or.inr (hbad hxb)
    have hmem : (x, y) ∈ C := ⟨⟨⟨hx, hy⟩, hf⟩, hb⟩
    exact hdist.not_ge (hpmin hmem)
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx y hy hdist hf
    by_contra! hbad
    have hb : x ∈ B ∨ y ∈ B := by
      by_cases hxb : x ∈ B
      · exact Or.inl hxb
      · exact Or.inr (hbad hxb)
    exact hnon ⟨(x, y), ⟨⟨⟨hx, hy⟩, hf⟩, hb⟩⟩

/-- A spatial modulus over a specified momentum set. -/
def UniformSpatialContinuityOn (H : Hamiltonian d) (Q : Set (Space d)) : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p ∈ Q, ∀ x y,
    ‖x - y‖ < δ → |H p x - H p y| ≤ η

/-- A permissible set for upper test momenta. -/
def UpperTestMomentum (u : SpaceTime d → ℝ) (D : Set (SpaceTime d))
    (Q : Set (Space d)) : Prop :=
  ∀ z ∈ D, ∀ φ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMax (fun a => u a - φ a) z → p ∈ Q

/-- A permissible set for lower test momenta. -/
def LowerTestMomentum (u : SpaceTime d → ℝ) (D : Set (SpaceTime d))
    (Q : Set (Space d)) : Prop :=
  ∀ z ∈ D, ∀ φ p r, HasFDerivAt φ (jet p r) z →
    IsLocalMin (fun a => u a - φ a) z → p ∈ Q

theorem upperTestMomentum_of_lipschitz {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x, z.2))) :
    UpperTestMomentum u D {p | ‖p‖ ≤ L} := by
  intro z hz φ p r hφ hm
  exact upper_test_spatial_norm hL (hLip z hz) hφ hm

theorem lowerTestMomentum_of_lipschitz {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x, z.2))) :
    LowerTestMomentum u D {p | ‖p‖ ≤ L} := by
  intro z hz φ p r hφ hm
  exact lower_test_spatial_norm hL (hLip z hz) hφ hm

/-- General bounded spatial cylinders allow independent spatial radius and
terminal time, needed for comparison of unbounded data. -/
def boundedOpenCylinder (center : Space d) (R T : ℝ) : Set (SpaceTime d) :=
  Metric.ball center R ×ˢ Set.Ioo 0 T

def boundedClosedCylinder (center : Space d) (R T : ℝ) : Set (SpaceTime d) :=
  Metric.closedBall center R ×ˢ Set.Icc 0 T

/-- D1 on a bounded cylinder before the top for upper semicontinuous
subsolutions and lower semicontinuous supersolutions. The uniform spatial
modulus needs only hold on the upper or lower test momentum set. -/
theorem bounded_cylinder_comparison_before_top_on (H : Hamiltonian d) (Q : Set (Space d))
    (hH : UniformSpatialContinuityOn H Q)
    (center : Space d) (R T : ℝ) (hT : 0 < T) (u w : SpaceTime d → ℝ)
    (hu : UpperSemicontinuousOn u (boundedClosedCylinder center R T))
    (hw : LowerSemicontinuousOn w (boundedClosedCylinder center R T))
    (hsub : IsSubsolution H (boundedOpenCylinder center R T) u)
    (hsup : IsSupersolution H (boundedOpenCylinder center R T) w)
    (hbase : ∀ y ∈ Metric.closedBall center R, u (y, 0) ≤ w (y, 0))
    (hside : ∀ y : Space d, ‖y - center‖ = R → ∀ s ∈ Set.Icc 0 T, u (y, s) ≤ w (y, s))
    (hmomentum : UpperTestMomentum u (boundedOpenCylinder center R T) Q ∨
      LowerTestMomentum w (boundedOpenCylinder center R T) Q) :
    ∀ z ∈ boundedClosedCylinder center R T, z.2 < T → u z ≤ w z := by
  intro z₀ hz₀ ht₀
  by_contra! hbad
  let K := boundedClosedCylinder center R T
  have hK : IsCompact K := (isCompact_closedBall center R).prod isCompact_Icc
  have hz₀' : z₀ ∈ K := hz₀
  let ζ := (u z₀ - w z₀) / 2
  have hζ : 0 < ζ := by dsimp [ζ]; linarith
  let α := ζ * (T - z₀.2) / 4
  have hα : 0 < α := by dsimp [α]; positivity
  have hnegw : UpperSemicontinuousOn (fun z => -w z) K :=
    continuous_neg.comp_lowerSemicontinuousOn_antitone hw (fun _ _ h => neg_le_neg h)
  have hdiffc : UpperSemicontinuousOn (fun a : SpaceTime d × SpaceTime d => u a.1 - w a.2) (K ×ˢ K) := by
    have hh := (hu.comp continuous_fst.continuousOn
      (show MapsTo Prod.fst (K ×ˢ K) K from fun _ ha => ha.1)).add
      (hnegw.comp continuous_snd.continuousOn
        (show MapsTo Prod.snd (K ×ˢ K) K from fun _ ha => ha.2))
    change UpperSemicontinuousOn (fun a : SpaceTime d × SpaceTime d => u a.1 + -w a.2)
      (K ×ˢ K) at hh
    simpa only [sub_eq_add_neg] using hh
  obtain ⟨ab, hab, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (K ×ˢ K).Nonempty from ⟨(z₀, z₀), hz₀', hz₀'⟩) (hK.prod hK) hdiffc
  let B := max 1 (u ab.1 - w ab.2)
  have hB : 1 ≤ B := le_max_left _ _
  have hB' : ∀ x ∈ K, ∀ y ∈ K, u x - w y ≤ B := by
    intro x hx y hy
    exact (hmax (show (x, y) ∈ K ×ˢ K from ⟨hx, hy⟩)).trans (le_max_right _ _)
  let κ := min ((T - z₀.2) / 2) (α / (B + 1))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκ₁ : κ ≤ (T - z₀.2) / 2 := min_le_left _ _
  have hκ₂ : κ ≤ α / (B + 1) := min_le_right _ _
  let τ := T - κ
  have hτT : τ < T := by dsimp [τ]; linarith
  have hτ0 : 0 < τ := by
    have hztime := hz₀.2.1
    dsimp [τ]
    linarith
  have hτz : z₀.2 ≤ τ := by dsimp [τ]; linarith
  let K' : Set (SpaceTime d) := Metric.closedBall center R ×ˢ Set.Icc 0 τ
  have hK' : IsCompact K' := (isCompact_closedBall center R).prod isCompact_Icc
  have hKK : K' ⊆ K := fun _ ha => ⟨ha.1, ha.2.1, ha.2.2.trans hτT.le⟩
  have hz₀'' : z₀ ∈ K' := ⟨hz₀.1, hz₀.2.1, hτz⟩
  have hcut : B + 1 ≤ α / κ := by
    apply (le_div_iff₀ hκ).mpr
    have hh := (le_div_iff₀ (show 0 < B + 1 by linarith)).mp hκ₂
    nlinarith
  let Boundary : Set (SpaceTime d) := {z | z.2 = 0 ∨ ‖z.1 - center‖ = R}
  have hBc : IsClosed Boundary :=
    (isClosed_eq continuous_snd continuous_const).union
      (isClosed_eq (continuous_fst.sub continuous_const).norm continuous_const)
  have hBord : ∀ z ∈ K, z ∈ Boundary → u z ≤ w z := by
    intro z hz hb
    rcases hb with hb | hb
    · have hh := hbase z.1 hz.1
      rw [← hb] at hh
      exact hh
    · exact hside z.1 hb z.2 hz.2
  obtain ⟨δB, hδB, hBclose⟩ := compact_boundary_gap hK hBc hdiffc hζ hBord
  obtain ⟨δH, hδH, hHmod⟩ := hH (α / T ^ 2) (by positivity)
  let δ := min δB δH
  have hδ : 0 < δ := lt_min hδB hδH
  have hδB' : δ ≤ δB := min_le_left _ _
  have hδH' : δ ≤ δH := min_le_right _ _
  let ε := δ ^ 2 / (4 * (B + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  let F : SpaceTime d × SpaceTime d → ℝ := fun a =>
    u a.1 - w a.2 - quadraticPenalty ε a.2 a.1 -
      topPenalty α T a.1 - topPenalty α T a.2
  have htopc : ContinuousOn (topPenalty α T) K' := by
    unfold topPenalty
    refine continuousOn_const.div
      (continuous_const.sub continuous_snd).continuousOn ?_
    intro a ha
    exact (sub_pos.mpr (ha.2.2.trans_lt hτT)).ne'
  have hqc : Continuous (fun a : SpaceTime d × SpaceTime d =>
      quadraticPenalty ε a.2 a.1) := by unfold quadraticPenalty; fun_prop
  have hFc : UpperSemicontinuousOn F (K' ×ˢ K') := by
    have hh := (((hdiffc.mono (Set.prod_mono hKK hKK)).add
      hqc.neg.continuousOn.upperSemicontinuousOn).add
      ((htopc.neg.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (K' ×ˢ K') K' from fun _ ha => ha.1)).upperSemicontinuousOn)).add
      ((htopc.neg.comp continuous_snd.continuousOn
        (show MapsTo Prod.snd (K' ×ˢ K') K' from fun _ ha => ha.2)).upperSemicontinuousOn)
    change UpperSemicontinuousOn (fun a : SpaceTime d × SpaceTime d =>
      u a.1 - w a.2 + -quadraticPenalty ε a.2 a.1 +
      -topPenalty α T a.1 + -topPenalty α T a.2) (K' ×ˢ K') at hh
    simpa only [F, sub_eq_add_neg] using hh
  have hF0 : ζ < F (z₀, z₀) := by
    have hh : α / (T - z₀.2) = ζ / 4 := by
      dsimp [α]
      field_simp [(sub_pos.mpr ht₀).ne']
    simp only [F, quadraticPenalty, sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, mul_zero, sub_zero, topPenalty, hh]
    dsimp [ζ] at *
    linarith
  obtain ⟨p, hp, hFp⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (show (K' ×ˢ K').Nonempty from ⟨(z₀, z₀), hz₀'', hz₀''⟩) (hK'.prod hK') hFc
  let x := p.1
  let y := p.2
  have hxy : (x, y) = p := Prod.eta p
  have hx : x ∈ K' := hp.1
  have hy : y ∈ K' := hp.2
  have hxK := hKK hx
  have hyK := hKK hy
  have hpositive : ζ < F (x, y) := by
    rw [hxy]
    exact hF0.trans_le (hFp (show (z₀, z₀) ∈ K' ×ˢ K' from ⟨hz₀'', hz₀''⟩))
  have htopx : 0 ≤ topPenalty α T x := topPenalty_nonneg hα.le (hx.2.2.trans_lt hτT)
  have htopy : 0 ≤ topPenalty α T y := topPenalty_nonneg hα.le (hy.2.2.trans_lt hτT)
  have hq0 := quadraticPenalty_nonneg hε y x
  have hBxy := hB' x hxK y hyK
  have hq : quadraticPenalty ε y x ≤ B := by
    change ζ < u x - w y - quadraticPenalty ε y x -
      topPenalty α T x - topPenalty α T y at hpositive
    linarith
  have hsq : ‖x.1 - y.1‖ ^ 2 + (x.2 - y.2) ^ 2 ≤ B * (2 * ε) := by
    unfold quadraticPenalty at hq
    rw [inv_mul_eq_div] at hq
    exact (div_le_iff₀ (show 0 < 2 * ε by positivity)).mp hq
  have hbound : B * (2 * ε) < δ ^ 2 := by
    have heq : ε * (4 * (B + 1)) = δ ^ 2 := by
      dsimp [ε]
      field_simp
    nlinarith [mul_pos hε (show 0 < B + 2 by linarith)]
  have hspace : ‖x.1 - y.1‖ < δ := by
    by_contra! hge
    have hh := pow_le_pow_left₀ hδ.le hge 2
    nlinarith [sq_nonneg (x.2 - y.2)]
  have htime : |x.2 - y.2| < δ := by
    by_contra! hge
    have hh := pow_le_pow_left₀ hδ.le hge 2
    rw [sq_abs] at hh
    nlinarith [sq_nonneg ‖x.1 - y.1‖]
  have hdist : dist x y < δ := by
    change max (dist x.1 y.1) (dist x.2 y.2) < δ
    rw [max_lt_iff, dist_eq_norm x.1 y.1, Real.dist_eq]
    exact ⟨hspace, htime⟩
  have hgap : ζ < u x - w y := by
    change ζ < u x - w y - quadraticPenalty ε y x -
      topPenalty α T x - topPenalty α T y at hpositive
    linarith
  obtain ⟨hxB, hyB⟩ := hBclose x hxK y hyK (hdist.trans_le hδB') hgap.le
  have hxn : ‖x.1 - center‖ < R := by
    have hle : ‖x.1 - center‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx.1
    exact lt_of_le_of_ne hle (fun he => hxB (Or.inr he))
  have hyn : ‖y.1 - center‖ < R := by
    have hle : ‖y.1 - center‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy.1
    exact lt_of_le_of_ne hle (fun he => hyB (Or.inr he))
  have hxt0 : 0 < x.2 := lt_of_le_of_ne hx.2.1 (fun he => hxB (Or.inl he.symm))
  have hyt0 : 0 < y.2 := lt_of_le_of_ne hy.2.1 (fun he => hyB (Or.inl he.symm))
  have hxtτ : x.2 < τ := by
    by_contra! hge
    have heq : x.2 = τ := le_antisymm hx.2.2 hge
    have htop : topPenalty α T x = α / κ := by simp [topPenalty, heq, τ]
    change ζ < u x - w y - quadraticPenalty ε y x -
      topPenalty α T x - topPenalty α T y at hpositive
    linarith
  have hytτ : y.2 < τ := by
    by_contra! hge
    have heq : y.2 = τ := le_antisymm hy.2.2 hge
    have htop : topPenalty α T y = α / κ := by simp [topPenalty, heq, τ]
    change ζ < u x - w y - quadraticPenalty ε y x -
      topPenalty α T x - topPenalty α T y at hpositive
    linarith
  let Kopen : Set (SpaceTime d) := Metric.ball center R ×ˢ Set.Ioo 0 τ
  have hKo : IsOpen Kopen := Metric.isOpen_ball.prod isOpen_Ioo
  have hKoK : Kopen ⊆ K' := fun z hz =>
    ⟨Metric.ball_subset_closedBall hz.1, hz.2.1.le, hz.2.2.le⟩
  have hnx : K' ∈ 𝓝 x := mem_of_superset (hKo.mem_nhds
    (show x ∈ Kopen from ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hxn, hxt0, hxtτ⟩)) hKoK
  have hny : K' ∈ 𝓝 y := mem_of_superset (hKo.mem_nhds
    (show y ∈ Kopen from ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hyn, hyt0, hytτ⟩)) hKoK
  have hm : IsLocalMax (fun a => u a - (quadraticPenalty ε y a + topPenalty α T a)) x := by
    change ∀ᶠ a in 𝓝 x, u a - (quadraticPenalty ε y a + topPenalty α T a) ≤
      u x - (quadraticPenalty ε y x + topPenalty α T x)
    filter_upwards [hnx] with a ha
    have hh := hFp (show (a,y) ∈ K' ×ˢ K' from ⟨ha, hy⟩)
    rw [← hxy] at hh
    change u a - w y - quadraticPenalty ε y a - topPenalty α T a -
      topPenalty α T y ≤ u x - w y - quadraticPenalty ε y x - topPenalty α T x -
      topPenalty α T y at hh
    linarith
  have hn : IsLocalMin (fun a => w a - (-quadraticPenalty ε x a - topPenalty α T a)) y := by
    change ∀ᶠ a in 𝓝 y, w y - (-quadraticPenalty ε x y - topPenalty α T y) ≤
      w a - (-quadraticPenalty ε x a - topPenalty α T a)
    filter_upwards [hny] with a ha
    have hh := hFp (show (x,a) ∈ K' ×ˢ K' from ⟨hx, ha⟩)
    rw [← hxy] at hh
    change u x - w a - quadraticPenalty ε a x - topPenalty α T x -
      topPenalty α T a ≤ u x - w y - quadraticPenalty ε y x - topPenalty α T x -
      topPenalty α T y at hh
    rw [quadraticPenalty_comm ε x a, quadraticPenalty_comm ε x y] at hh
    linarith
  have hxo : x ∈ boundedOpenCylinder center R T :=
    ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hxn, hxt0, hxtτ.trans hτT⟩
  have hyo : y ∈ boundedOpenCylinder center R T :=
    ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hyn, hyt0, hytτ.trans hτT⟩
  have hineq := doubling_viscosity_inequality hε hxo hyo (hxtτ.trans hτT)
    (hytτ.trans hτT) hsub hsup hm hn
  have hpQ : ε⁻¹ • (x.1 - y.1) ∈ Q := by
    rcases hmomentum with hUpper | hLower
    · have hd := (quadraticPenalty_derivative hε.ne' y x).add
        (topPenalty_derivative (α := α) (hxtτ.trans hτT))
      rw [jet_add, add_zero] at hd
      exact hUpper x hxo _ _ _ hd hm
    · have hd := (quadraticPenalty_derivative hε.ne' x y).neg.sub
        (topPenalty_derivative (α := α) (hytτ.trans hτT))
      have heq : -jet (ε⁻¹ • (y.1 - x.1)) ((y.2 - x.2) / ε) -
          jet 0 (α / (T - y.2) ^ 2) =
          jet (ε⁻¹ • (x.1 - y.1)) ((x.2 - y.2) / ε - α / (T - y.2) ^ 2) := by
        apply ContinuousLinearMap.ext
        intro a
        simp [jet_apply, plane, inner_sub_left, real_inner_smul_left]
        ring
      rw [heq] at hd
      exact hLower y hyo _ _ _ hd hn
  have hhm := hHmod (ε⁻¹ • (x.1 - y.1)) hpQ y.1 x.1
    (by simpa only [norm_sub_rev] using hspace.trans_le hδH')
  have hdd := (le_abs_self _).trans hhm
  have htx : α / T ^ 2 ≤ α / (T - x.2) ^ 2 := by
    exact div_le_div_of_nonneg_left hα.le (sq_pos_of_pos (sub_pos.mpr (hxtτ.trans hτT)))
      (pow_le_pow_left₀ (sub_nonneg.mpr (hxtτ.trans hτT).le) (by linarith) 2)
  have hty : α / T ^ 2 ≤ α / (T - y.2) ^ 2 := by
    exact div_le_div_of_nonneg_left hα.le (sq_pos_of_pos (sub_pos.mpr (hytτ.trans hτT)))
      (pow_le_pow_left₀ (sub_nonneg.mpr (hytτ.trans hτT).le) (by linarith) 2)
  linarith [div_pos hα (sq_pos_of_pos hT)]

/-- D1 through the top of a bounded cylinder of arbitrary radius. -/
theorem bounded_cylinder_comparison_through_top_on (H : Hamiltonian d) (Q : Set (Space d))
    (hH : UniformSpatialContinuityOn H Q)
    (center : Space d) (R T : ℝ) (hT : 0 < T) (u w : SpaceTime d → ℝ)
    (hu : ContinuousOn u (boundedClosedCylinder center R T))
    (hw : ContinuousOn w (boundedClosedCylinder center R T))
    (hsub : IsSubsolution H (boundedOpenCylinder center R T) u)
    (hsup : IsSupersolution H (boundedOpenCylinder center R T) w)
    (hbase : ∀ y ∈ Metric.closedBall center R, u (y, 0) ≤ w (y, 0))
    (hside : ∀ y : Space d, ‖y - center‖ = R → ∀ s ∈ Set.Icc 0 T, u (y, s) ≤ w (y, s))
    (hmomentum : UpperTestMomentum u (boundedOpenCylinder center R T) Q ∨
      LowerTestMomentum w (boundedOpenCylinder center R T) Q) :
    ∀ z ∈ boundedClosedCylinder center R T, u z ≤ w z :=
  cylinder_product_order_through_top (Metric.closedBall center R) hT hu hw
    (bounded_cylinder_comparison_before_top_on H Q hH center R T hT u w
      hu.upperSemicontinuousOn hw.lowerSemicontinuousOn hsub hsup hbase hside hmomentum)

/-- Equal spatial radius and horizon, as in the exact trap comparison. -/
theorem cylinder_comparison_before_top_on (H : Hamiltonian d) (Q : Set (Space d))
    (hH : UniformSpatialContinuityOn H Q)
    (center : Space d) (T : ℝ) (hT : 0 < T) (u w : SpaceTime d → ℝ)
    (hu : UpperSemicontinuousOn u (closedCylinder center T))
    (hw : LowerSemicontinuousOn w (closedCylinder center T))
    (hsub : IsSubsolution H (openCylinder center T) u)
    (hsup : IsSupersolution H (openCylinder center T) w)
    (hbase : ∀ y ∈ Metric.closedBall center T, u (y, 0) ≤ w (y, 0))
    (hside : ∀ y : Space d, ‖y - center‖ = T → ∀ s ∈ Set.Icc 0 T, u (y, s) ≤ w (y, s))
    (hmomentum : UpperTestMomentum u (openCylinder center T) Q ∨
      LowerTestMomentum w (openCylinder center T) Q) :
    ∀ z ∈ closedCylinder center T, z.2 < T → u z ≤ w z :=
  bounded_cylinder_comparison_before_top_on H Q hH center T T hT u w hu hw
    hsub hsup hbase hside hmomentum

/-- A uniform spatial modulus over all momenta makes the momentum condition
automatic. -/
theorem cylinder_comparison_before_top (H : Hamiltonian d)
    (hH : UniformSpatialContinuity H)
    (center : Space d) (T : ℝ) (hT : 0 < T) (u w : SpaceTime d → ℝ)
    (hu : UpperSemicontinuousOn u (closedCylinder center T))
    (hw : LowerSemicontinuousOn w (closedCylinder center T))
    (hsub : IsSubsolution H (openCylinder center T) u)
    (hsup : IsSupersolution H (openCylinder center T) w)
    (hbase : ∀ y ∈ Metric.closedBall center T, u (y, 0) ≤ w (y, 0))
    (hside : ∀ y : Space d, ‖y - center‖ = T → ∀ s ∈ Set.Icc 0 T, u (y, s) ≤ w (y, s)) :
    ∀ z ∈ closedCylinder center T, z.2 < T → u z ≤ w z := by
  have hH' : UniformSpatialContinuityOn H Set.univ := by
    intro η hη
    obtain ⟨δ, hδ, hh⟩ := hH η hη
    exact ⟨δ, hδ, fun p _ x y => hh p x y⟩
  exact cylinder_comparison_before_top_on H Set.univ hH' center T hT u w
    hu hw hsub hsup hbase hside (Or.inl (fun _ _ _ _ _ _ _ => Set.mem_univ _))

/-- Continuous solutions compare also at the top time. -/
theorem cylinder_comparison_uniform (H : Hamiltonian d)
    (hH : UniformSpatialContinuity H) : CylinderOrder H := by
  intro center T hT u w hu hw hsub hsup hbase hside
  exact cylinder_order_through_top hT hu hw
    (cylinder_comparison_before_top H hH center T hT u w hu.upperSemicontinuousOn
      hw.lowerSemicontinuousOn hsub hsup hbase hside)

end FiniteRange.HJ
