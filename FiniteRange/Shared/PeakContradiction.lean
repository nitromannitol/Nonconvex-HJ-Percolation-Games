import FiniteRange.Shared.SphereWitness
import FiniteRange.Shared.Peak

/-! HJ G6. If every boundary slope has a sufficiently high exterior
estimate, no sphere witness can coexist with recurrent low values. -/
open Set Metric Filter
open scoped NNReal RealInnerProductSpace
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d : ℕ} {p y : Space d} {K : Set (Space d)}
    {δ M T k k' a c C η r : ℝ} {S : Evolution d} {w : Space d → ℝ}

theorem drift_continuous {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hsp : ∀ s ≥ 0, SpatialLipschitz L (S s (plane p)))
    (ht : ∀ x s t, 0 ≤ s → 0 ≤ t → |S s (plane p) x - S t (plane p) x| ≤ A * |s-t|)
    (y : Space d) (k : ℝ) :
    ContinuousOn (fun z : ℝ × Space d => drifted S p y k z.1 z.2) (Ici 0 ×ˢ univ) := by
  have h : LipschitzOnWith (⟨A+L,by positivity⟩ : ℝ≥0)
      (fun z : ℝ × Space d => S z.1 (plane p) z.2) (Ici 0 ×ˢ univ) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro z hz u hu
    change dist (S z.1 (plane p) z.2) (S u.1 (plane p) u.2) ≤ (A+L)*dist z u
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,dist_eq_norm,add_mul]
    exact (abs_sub_le _ (S u.1 (plane p) z.2) _).trans (add_le_add
      ((ht _ _ _ hz.1 hu.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hA))
      ((hsp _ hu.1 _ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hL)))
  exact (h.continuousOn.sub continuousOn_const).add
    (continuousOn_const.mul continuous_fst.continuousOn)

variable {Ω : Type*} {F : Ω → Evolution d}

theorem no_high_boundary (h : PlaneBounds F p c C M) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hK : IsCompact K) (hconv : StrictConvex ℝ K) (hp : p ∈ interior K)
    (hcap : ∀ q ∈ K, ‖q‖ ≤ witnessCap p C) (ha : a < k) (hk : k < c) (hk' : k < k')
    (η : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ ω y r w, SphereWitness (F ω) p K δ M T c C η y r w →
      (∃ᶠ t in atTop, affineDecrease (F ω) t 0 p < a) →
      ∃ t ≥ T^((1:ℝ)/4), ∃ x : Space d, ‖x‖ ≤ T*t ∧
        ∃ q ∈ frontier K, affineDecrease (F ω) t x q < k' := by
  have hc := h.constant
  have hc' : 1 ≤ 4*C := by linarith
  have hP : 0 < witnessCap p C := by unfold witnessCap; linarith [norm_nonneg p]
  obtain ⟨L,A,hL,hA,hCL,_,hsp,htm⟩ := h.moduli
  obtain ⟨σ,hσ,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  let B := A + |k| + 1
  have hB : 0 < B := by unfold B; positivity
  let ε := (k'-k)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hk')
  have hn : K.Nonempty := ⟨p,interior_subset hp⟩
  obtain ⟨τ,hτ,hτ',herr⟩ := support_step_size hK hconv hP hcap
    (zero_lt_one.trans_le h.speed) he hB hσ
  filter_upwards [peak_scale (d := d) hc' hτ hd M,eventually_gt_atTop 0]
    with T hscale hT ω y r w hw hlo
  let g := fun x => supportValue K (x-y) + δ*r
  have hg : Continuous g := ((continuous_support hK hn hcap).comp
    (continuous_id.sub continuous_const)).add continuous_const
  have hv := drift_continuous hL hA (hsp ω) (htm ω) y k
  have hzero := (h.semi ω).1 _ (spatialLipschitz_uniformContinuous (norm_nonneg p)
    (plane_lipschitz le_rfl))
  have hsup (z : Space d) : plane p (z-y) + σ*‖z-y‖ ≤ supportValue K (z-y) :=
    support_lower hK hball hσ _
  have hu (t : ℝ) (ht : 0 ≤ t) (z : Space d) :
      drifted (F ω) p y k t z - g z ≤ B*t - σ*‖z-y‖ := by
    have hh := (abs_le.mp (htm ω z t 0 ht le_rfl)).2
    rw [hzero,sub_zero,abs_of_nonneg ht] at hh
    unfold drifted g B
    linarith only [hh,ht,hsup z,plane_sub p z y,mul_nonneg hd.le hw.pos.le,
      mul_le_mul_of_nonneg_right (le_abs_self k) ht]
  obtain ⟨x,s,hs,hpos,hcmp⟩ := positive_peak hg hv hB hσ hu ha hlo
  have hsp' : ∀ t ≥ 0, SpatialLipschitz (witnessCap p C) (F ω t (plane p)) := by
    intro t ht u v
    exact (hsp ω t ht u v).trans (mul_le_mul_of_nonneg_right
      (by unfold witnessCap; linarith [norm_nonneg p]) (norm_nonneg _))
  have hx : δ*r ≤ 4*C*‖x-y‖ := by
    rcases le_total ‖x-y‖ r with hin | hout
    · have hinit (z : Space d) : drifted (F ω) p y k 0 z ≤ w z := by
        rw [drifted,hzero,mul_zero,add_zero,plane_sub]
        simpa using (hw.bounds (z-y)).1
      have hbd (z : Space d) (hz : ‖z-y‖ = r) : g z ≤ w z := by
        obtain ⟨q,hq,heq⟩ := support_attained hK hn (z-y)
        have hh := hw.sphere (z-y) hz q hq
        rw [add_sub_cancel] at hh
        unfold g
        rw [heq]
        unfold plane at hh
        linarith [mul_pos hd hw.pos]
      have hh := witness_at_peak hs h.speed hP.le (h.add ω) (h.semi ω) (h.localOrder ω)
        hsp' hw.lip hv hw.pos hw.small hk hw.step hinit hbd hpos hcmp hin
      have hhi := (hw.bounds (x-y)).2
      rw [add_sub_cancel] at hhi
      unfold g at hh
      linarith [hsup x,mul_nonneg hσ.le (norm_nonneg (x-y))]
    exact (mul_le_mul hd' hout hw.pos.le zero_le_one).trans
      (mul_le_mul_of_nonneg_right hc' (norm_nonneg _))
  obtain ⟨ht,hx'⟩ := hscale r hw.large x y hw.center hx
  have ht0 := (Real.rpow_pos_of_pos hT _).trans_le ht
  have hts : τ*‖x-y‖ ≤ s := by
    apply le_of_mul_le_mul_left _ hB
    linarith only [hu s hs.le x,hpos,mul_le_mul_of_nonneg_right hτ'.le (norm_nonneg (x-y))]
  obtain ⟨q,hq,hval⟩ := support_attained hK hn (x-y)
  have hne : x-y ≠ 0 := by intro heq; simp [heq] at ht0
  refine ⟨_,ht,x,hx',q,support_frontier hK hq hne hval,?_⟩
  let D := drifted (F ω) p y k s x - supportValue K (x-y)
  have hprev (z : Space d) :
      drifted (F ω) p y k (s-τ*‖x-y‖) z ≤ supportValue K (z-y)+D := by
    have hh := hcmp _ ⟨sub_nonneg.mpr hts,sub_le_self _ ht0.le⟩ z
    unfold g at hh
    unfold D
    linarith
  have hh := support_peak ht0 hts (h.add ω) (h.semi ω) (h.localOrder ω)
    (hsp' _ (sub_nonneg.mpr hts)) (hcap q hq) (herr _ _ hq hval)
    (show drifted (F ω) p y k s x = supportValue K (x-y)+D by unfold D; ring) hprev
  unfold ε at hh
  linarith

end FiniteRange.HJ
