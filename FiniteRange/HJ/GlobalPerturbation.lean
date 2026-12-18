import FiniteRange.HJ.CauchyComparison
import FiniteRange.HJ.FinitePropagation
import FiniteRange.HJ.Rescaling

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- D1 applied after shifting time slopes gives the G10 perturbation
estimate for continuous momentum dependence. Only the momenta in the
test radius of one Lipschitz solution are used. -/
theorem cauchy_hamiltonian_perturbation {H K : Hamiltonian d} {g : Space d → ℝ}
    {u w : SpaceTime d → ℝ} {L e : ℝ} (hL : 0 ≤ L) (he : 0 ≤ e)
    (hx : UniformSpatialContinuityOn K {p | ‖p‖ ≤ L+1})
    (hp : UniformMomentumContinuityOn K {p | ‖p‖ ≤ L+1})
    (hu : IsCauchySolution H g u) (hw : IsCauchySolution K g w)
    (hsp : ∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t)))
    (hpert : ∀ p x, ‖p‖ ≤ L → |H p x-K p x| ≤ e) :
    ∀ x t, 0 ≤ t → |u (x,t)-w (x,t)| ≤ e*t := by
  intro x t ht
  let T := t+1
  have hT : 0 < T := by dsimp [T]; linarith
  have hdom : openStrip d T ⊆ positiveTime d := fun z hz => ⟨Set.mem_univ _,hz.2.1⟩
  have huc := hu.2.2 T hT.le
  have hwc := hw.2.2 T hT.le
  obtain ⟨C,hC,hCu⟩ := uniform_strip_deviation hT.le huc
  obtain ⟨D,hD,hDw⟩ := uniform_strip_deviation hT.le hwc
  have hbound : ∀ z ∈ closedStrip d T, |u z-w z| ≤ C+D := by
    intro z hz
    have h₁ := hCu z.1 z.2 hz.2.1 hz.2.2
    have h₂ := hDw z.1 z.2 hz.2.1 hz.2.2
    rw [hu.2.1] at h₁
    rw [hw.2.1] at h₂
    exact (abs_sub_le (u z) (g z.1) (w z)).trans (add_le_add h₁ (by rwa [abs_sub_comm]))
  have hsub := subsolution_restrict_open hu.1.2.1 (isOpen_openStrip d T) hdom
  have hsup := supersolution_restrict_open hu.1.2.2 (isOpen_openStrip d T) hdom
  have hsubw := subsolution_restrict_open hw.1.2.1 (isOpen_openStrip d T) hdom
  have hsupw := supersolution_restrict_open hw.1.2.2 (isOpen_openStrip d T) hdom
  have hsub' := subsolution_shift_hamiltonian (K := K) (e := e) (isOpen_openStrip d T) hL
    (fun z hz => hsp z.2 hz.2.1.le) hsub
    (fun z hz p hp => by linarith [(abs_le.mp (hpert p z.1 hp)).1])
  have hsup' := supersolution_shift_hamiltonian (K := K) (e := e) (isOpen_openStrip d T) hL
    (fun z hz => hsp z.2 hz.2.1.le) hsup
    (fun z hz p hp => (abs_le.mp (hpert p z.1 hp)).2)
  have hcont : Continuous (fun z : SpaceTime d => e*z.2) := continuous_const.mul continuous_snd
  have hbase₁ : ∀ x, u (x,0)-e*0 ≤ w (x,0) := by intro x; rw [hu.2.1,hw.2.1]; simp
  have hbase₂ : ∀ x, w (x,0) ≤ u (x,0)+e*0 := by intro x; rw [hu.2.1,hw.2.1]; simp
  have hgrowth₁ : ∀ z ∈ closedStrip d T, u z-e*z.2-w z ≤ C+D := by
    intro z hz
    linarith [(abs_le.mp (hbound z hz)).2,mul_nonneg he hz.2.1]
  have hgrowth₂ : ∀ z ∈ closedStrip d T, w z-(u z+e*z.2) ≤ C+D := by
    intro z hz
    linarith [(abs_le.mp (hbound z hz)).1,mul_nonneg he hz.2.1]
  have hsp₁ : ∀ z ∈ openStrip d T, SpatialLipschitz L (fun x => u (x,z.2)-e*z.2) := by
    intro z hz
    simpa only [sub_eq_add_neg] using spatialLipschitz_add_const (hsp z.2 hz.2.1.le) (-(e*z.2))
  have hsp₂ : ∀ z ∈ openStrip d T, SpatialLipschitz L (fun x => u (x,z.2)+e*z.2) :=
    fun z hz => spatialLipschitz_add_const (hsp z.2 hz.2.1.le) (e*z.2)
  have hz : (x,t) ∈ closedStrip d T := ⟨Set.mem_univ _,ht,by dsimp [T]; linarith⟩
  have htT : t < T := by dsimp [T]; linarith
  have hl := strip_comparison_lipschitz_sub hL hx hp hT
    (huc.continuousOn.sub hcont.continuousOn).upperSemicontinuousOn
    hwc.continuousOn.lowerSemicontinuousOn hsub' hsupw hsp₁ hbase₁ hgrowth₁ (x,t) hz htT
  have hh := strip_comparison_lipschitz_super hL hx hp hT
    hwc.continuousOn.upperSemicontinuousOn
    (huc.continuousOn.add hcont.continuousOn).lowerSemicontinuousOn
    hsubw hsup' hsp₂ hbase₂ hgrowth₂ (x,t) hz htT
  change u (x,t)-e*t ≤ w (x,t) at hl
  change w (x,t) ≤ u (x,t)+e*t at hh
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The G10 affine-limit transfer for one sample, under uniform deterministic
perturbation estimates on each compact slope ball. -/
theorem affine_approximation_transfer {S : Evolution d} {Sj : ℕ → Evolution d}
    {barj : ℕ → Space d → ℝ} (hconv : ∀ j, UniformAffineConvergence (Sj j) (barj j))
    (hpert : ∀ P ≥ 0, ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ j t, 0 < t → ∀ x p, ‖p‖ ≤ P →
        |affineDecrease (Sj j) t x p-affineDecrease S t x p| ≤ e j) :
    ∃ barH : Space d → ℝ, UniformAffineConvergence S barH ∧
      ∀ P ≥ 0, TendstoUniformlyOn barj barH atTop {p | ‖p‖ ≤ P} := by
  have ht : ∀ j p, Tendsto (fun t : ℝ => affineDecrease (Sj j) t 0 p) atTop (𝓝 (barj j p)) := by
    intro j p
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨t₀,ht₀⟩ := hconv j ‖p‖ 0 (ε/2) (norm_nonneg _) le_rfl (half_pos hε)
    filter_upwards [eventually_ge_atTop t₀,eventually_gt_atTop 0] with t h₁ h₂
    rw [Real.dist_eq]
    exact (ht₀ t h₁ h₂ 0 p (by simp) le_rfl).trans_lt (by linarith)
  have hbound : ∀ P ≥ 0, ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
      (∀ j t, 0 < t → ∀ x p, ‖p‖ ≤ P →
        |affineDecrease (Sj j) t x p-affineDecrease S t x p| ≤ e j) ∧
      ∀ i j p, ‖p‖ ≤ P → |barj i p-barj j p| ≤ e i+e j := by
    intro P hP
    obtain ⟨e,he,het,hp⟩ := hpert P hP
    refine ⟨e,he,het,hp,?_⟩
    intro i j p hq
    apply le_of_tendsto (((ht i p).sub (ht j p)).abs)
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (abs_sub_le _ (affineDecrease S t 0 p) _).trans
      (add_le_add (hp i t ht 0 p hq) (by rw [abs_sub_comm]; exact hp j t ht 0 p hq))
  have hc : ∀ p, CauchySeq (fun j => barj j p) := by
    intro p
    obtain ⟨e,he,het,_,hb⟩ := hbound ‖p‖ (norm_nonneg _)
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (het.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N,?_⟩
    intro i hi j hj
    rw [Real.dist_eq]
    exact (hb i j p le_rfl).trans_lt (by linarith [hN i hi,hN j hj])
  choose barH hbarH using fun p => cauchySeq_tendsto_of_complete (hc p)
  refine ⟨barH,?_,?_⟩
  · intro P J η hP hJ hη
    obtain ⟨e,he,het,hp,hb⟩ := hbound P hP
    obtain ⟨j,hj⟩ := (het.eventually (Iio_mem_nhds (show 0 < η/3 by positivity))).exists
    obtain ⟨t₀,ht₀⟩ := hconv j P J (η/3) hP hJ (by positivity)
    refine ⟨t₀,?_⟩
    intro t htt₀ ht x p hx hq
    have hdist : |barj j p-barH p| ≤ e j := by
      have h := ((tendsto_const_nhds.sub (hbarH p)).abs :
        Tendsto (fun i => |barj j p-barj i p|) atTop (𝓝 |barj j p-barH p|))
      exact le_of_tendsto_of_tendsto' h (by simpa using het.const_add (e j))
        (fun i => hb j i p hq)
    have h₁ := hp j t ht x p hq
    have h₂ := ht₀ t htt₀ ht x p hx hq
    have h₃ := abs_sub_le (affineDecrease S t x p) (affineDecrease (Sj j) t x p) (barH p)
    rw [abs_sub_comm] at h₁
    have h₄ := abs_sub_le (affineDecrease (Sj j) t x p) (barj j p) (barH p)
    linarith
  · intro P hP
    obtain ⟨e,he,het,_,hb⟩ := hbound P hP
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [het.eventually (Iio_mem_nhds hε)] with j hj p hq
    rw [Real.dist_eq]
    have hdist : |barH p-barj j p| ≤ e j := by
      exact le_of_tendsto_of_tendsto' (((hbarH p).sub_const _).abs)
        (by simpa using het.add_const (e j)) (fun i => hb i j p hq)
    exact hdist.trans_lt hj

end FiniteRange.HJ
