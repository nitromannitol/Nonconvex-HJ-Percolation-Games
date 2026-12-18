import FiniteRange.Shared.PeakStep

/-! A compact-strip maximum for the support comparison. First maximize
against the support function alone. A larger excess over the contact witness
would have an interior maximum on the closed ball, excluded by the short step.
This is equivalent to maximizing against the patched minimum in HJ §5. -/
open Set Metric Filter
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d : ℕ} {p x y : Space d} {S : Evolution d}
    {k a M P s T r D c A B σ : ℝ} {g w : Space d → ℝ}

theorem positive_peak (hg : Continuous g)
    (hv : ContinuousOn (fun z : ℝ × Space d => drifted S p y k z.1 z.2) (Ici 0 ×ˢ univ))
    (hB : 0 < B) (hσ : 0 < σ)
    (hu : ∀ t ≥ 0, ∀ z, drifted S p y k t z - g z ≤ B*t - σ*‖z-y‖)
    (ha : a < k) (hlo : ∃ᶠ t in atTop, affineDecrease S t 0 p < a) :
    ∃ x s, 0 < s ∧ g x < drifted S p y k s x ∧
      ∀ t ∈ Icc 0 s, ∀ z, drifted S p y k t z - g z ≤ drifted S p y k s x - g x := by
  obtain ⟨u,hl,hu₀,hu'⟩ := (hlo.and_eventually ((eventually_gt_atTop 0).and
    (eventually_gt_atTop ((g 0 + plane p y - plane p 0)/(k-a))))).exists
  have hpos : 0 < drifted S p y k u 0 - g 0 := by
    unfold drifted
    linarith only [recover_plane_evolution S hu₀ 0 p, mul_lt_mul_of_pos_left hl hu₀,
      (div_lt_iff₀ (sub_pos.mpr ha)).mp hu']
  let R := B*u/σ
  have h₀ : (u,(0:Space d)) ∈ Icc 0 u ×ˢ closedBall y R := by
    refine ⟨⟨hu₀.le,le_rfl⟩,mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm]
    exact (le_div_iff₀' hσ).mpr (by linarith [hu u hu₀.le 0])
  let f := fun z : ℝ × Space d => drifted S p y k z.1 z.2 - g z.2
  have hf : ContinuousOn f (Icc 0 u ×ˢ closedBall y R) :=
    (hv.mono fun _ h => ⟨h.1.1,mem_univ _⟩).sub (hg.comp continuous_snd).continuousOn
  obtain ⟨⟨s,x⟩,⟨⟨hs,hs'⟩,_⟩,hm⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_,h₀⟩ hf
  have hm' : 0 < drifted S p y k s x - g x := hpos.trans_le (hm h₀)
  have hs0 : 0 < s := by
    by_contra! hn
    linarith [hu s hs x, mul_nonneg hσ.le (norm_nonneg (x-y)),mul_nonpos_of_nonneg_of_nonpos hB.le hn]
  refine ⟨x,s,hs0,sub_pos.mp hm',?_⟩
  intro t ht z
  have htu := ht.2.trans hs'
  by_cases hz : z ∈ closedBall y R
  · exact hm (show (t,z) ∈ Icc 0 u ×ˢ closedBall y R from ⟨⟨ht.1,htu⟩,hz⟩)
  rw [mem_closedBall,dist_eq_norm,not_le] at hz
  have hR := (div_lt_iff₀' hσ).mp hz
  linarith [hu t ht.1 z,mul_le_mul_of_nonneg_left htu hB.le]

theorem witness_at_peak (hs : 0 < s) (hM : 1 ≤ M) (hP : 0 ≤ P)
    (hadd : AddsConstants S) (hsemi : IsEvolutionSemigroup S) (hloc : LocalOrder S P M)
    (hsp : ∀ t ≥ 0, SpatialLipschitz P (S t (plane p))) (hw : SpatialLipschitz P w)
    (hv : ContinuousOn (fun z : ℝ × Space d => drifted S p y k z.1 z.2) (Ici 0 ×ˢ univ))
    (_hr : 0 < r) (hD : r < D) (hk : k < c)
    (hstep : ∀ z h, ‖z‖ < D → 0 < h → h < D → S h w (y+z) ≤ w (y+z)-c*h)
    (hinit : ∀ z, drifted S p y k 0 z ≤ w z)
    (hball : ∀ z, ‖z-y‖ = r → g z ≤ w z)
    (hpos : g x < drifted S p y k s x)
    (hcmp : ∀ t ∈ Icc 0 s, ∀ z, drifted S p y k t z - g z ≤ drifted S p y k s x - g x)
    (hx : ‖x-y‖ ≤ r) : g x ≤ w x := by
  let f := fun z : ℝ × Space d => drifted S p y k z.1 z.2 - w z.2
  have h₀ : (s,x) ∈ Icc 0 s ×ˢ closedBall y r :=
    ⟨⟨hs.le,le_rfl⟩,mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have hf : ContinuousOn f (Icc 0 s ×ˢ closedBall y r) :=
    (hv.mono fun _ h => ⟨h.1.1,mem_univ _⟩).sub
      ((spatialLipschitz_uniformContinuous hP hw).continuous.comp continuous_snd).continuousOn
  obtain ⟨⟨u,z⟩,⟨hu,hz⟩,hm⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_,h₀⟩ hf
  have hh : drifted S p y k s x - w x ≤ drifted S p y k u z - w z := hm h₀
  have hz' : ‖z-y‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hz
  rcases hz'.eq_or_lt with h | h
  · linarith [hball z h,hcmp u hu z]
  rcases hu.1.eq_or_lt with hu' | hu'
  · change 0 = u at hu'
    subst u
    linarith [hinit z]
  have hh' := exclude_inner_peak (A := drifted S p y k u z - w z) hu' hM hP hadd
    hsemi hloc hsp hw h hD hk hstep (fun t ht z' hz'' => by
      have hi : drifted S p y k t z' - w z' ≤ drifted S p y k u z - w z :=
        hm (show (t,z') ∈ Icc 0 s ×ˢ closedBall y r from ⟨⟨ht.1,ht.2.trans hu.2⟩,hz''⟩)
      linarith)
  linarith

end FiniteRange.HJ
