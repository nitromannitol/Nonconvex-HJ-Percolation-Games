import FiniteRange.HJ.TrapPoisson
import FiniteRange.HJ.TrapSmoothness

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- All the spatial points requested by a restriction of the Hamiltonian.
The total support radius is exactly 1/4+1/8. -/
def trapNeighborhood (E : Set (Space d)) : Set (Space d) :=
  ⋃ x : E, Metric.ball (x : Space d) (3/8)

theorem trapNeighborhood_open (E : Set (Space d)) :
    IsOpen (trapNeighborhood E) := isOpen_iUnion fun _ => Metric.isOpen_ball

theorem trapNeighborhood_disjoint {E F : Set (Space d)}
    (h : SeparatedBy (3/4) E F) : Disjoint (trapNeighborhood E) (trapNeighborhood F) := by
  obtain ⟨r,hr,hsep⟩ := h
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx⟩ := mem_iUnion.mp hz
  obtain ⟨y,hy⟩ := mem_iUnion.mp hw
  have hxy := hsep x x.property y y.property
  have ht := dist_triangle (x:Space d) z y
  rw [dist_comm (x:Space d) z] at ht
  linarith [Metric.mem_ball.mp hx,Metric.mem_ball.mp hy]

/-- Restricting the point input to a spatial set preserves local boundedness
of the marks. -/
theorem restricted_types_bounded {ξ : TrapConfiguration d}
    (hξ : LocallyBoundedTypes ξ) (E : Set (Space d)) :
    LocallyBoundedTypes (fun m => ξ m ∩ E) := by
  intro y R
  exact (hξ y R).mono fun m hm => by
    obtain ⟨hm,z,hz,hzy⟩ := hm
    exact ⟨hm,z,hz.1,hzy⟩

/-- The Poisson input outside the radius-3/8 neighborhood is irrelevant
to every momentum at the observation point. -/
theorem trapHamiltonian_restrict (K : TrapKernel d) (ξ : TrapConfiguration d)
    {E : Set (Space d)} {x : Space d}
    (hE : Metric.ball x (3/8) ⊆ E) (p : Space d) :
    trapHamiltonian K ξ p x = trapHamiltonian K (fun m => ξ m ∩ E) p x := by
  unfold trapHamiltonian
  congr 1
  funext y
  by_cases hy : ‖x-y‖ < 1/8
  · have ht : nearbyTypes ξ y (1/4) = nearbyTypes (fun m => ξ m ∩ E) y (1/4) := by
      ext m
      constructor
      · rintro ⟨hm,z,hz,hzy⟩
        refine ⟨hm,z,⟨hz,hE ?_⟩,hzy⟩
        rw [Metric.mem_ball,dist_eq_norm]
        have hh := norm_add_le (z-y) (y-x)
        rw [show z-y+(y-x)=z-x by abel,norm_sub_rev y x] at hh
        linarith
      · rintro ⟨hm,z,hz,hzy⟩
        exact ⟨hm,z,hz.1,hzy⟩
    exact congrArg (fun n => K.φ (x-y)*trapMomentum n p) (congrArg sSup ht)
  · rw [K.outside _ (le_of_not_gt hy),zero_mul,zero_mul]

omit [MeasurableSpace Ω] in
/-- Joint measurability of the largest type using only the count
evaluations in the prescribed measurable subset. -/
theorem measurable_restricted_largestType (Q : TrapCountData d Ω)
    {E : Set (Space d)} (hE : MeasurableSet E) :
    @Measurable (Ω × Space d) ℕ
      ((poissonSigma (fun ω i => Q.count ω i.1 i.2) E).prod inferInstance) inferInstance
      (fun z => largestType (fun m => Q.points z.1 m ∩ E) z.2) := by
  letI : MeasurableSpace Ω := poissonSigma (fun ω i => Q.count ω i.1 i.2) E
  apply measurable_of_Iic
  intro n
  let A : ℕ → Set (Ω × Space d) := fun m => if n<m ∧ 2≤m then
    {z | ∃ y ∈ Q.points z.1 m ∩ E, ‖y-z.2‖ < 1/4} else ∅
  have hm : ∀ m, MeasurableSet (A m) := by
    intro m
    unfold A
    split_ifs
    · exact measurable_count_hit_local Q hE m
    · exact MeasurableSet.empty
  have he : (fun z : Ω × Space d => largestType (fun m => Q.points z.1 m ∩ E) z.2) ⁻¹' Iic n =
      (⋃ m, A m)ᶜ := by
    ext z
    constructor
    · intro hz ha
      obtain ⟨j,hj⟩ := mem_iUnion.mp ha
      by_cases h : n<j ∧ 2≤j
      · have hh : ∃ y ∈ Q.points z.1 j ∩ E, ‖y-z.2‖ < 1/4 := by simpa [A,h] using hj
        obtain ⟨y,hy,hyz⟩ := hh
        exact h.1.not_ge ((largestType_le_iff (restricted_types_bounded (Q.locallyBounded z.1) E)
          z.2 n).mp hz j ⟨h.2,y,hy,hyz⟩)
      · simp [A,h] at hj
    · intro hz
      apply (largestType_le_iff (restricted_types_bounded (Q.locallyBounded z.1) E) z.2 n).mpr
      intro j hj
      by_contra! hnj
      obtain ⟨h₂,y,hy,hyz⟩ := hj
      exact hz (mem_iUnion.mpr ⟨j,by simpa [A,hnj,h₂] using
        (show ∃ y ∈ Q.points z.1 j ∩ E, ‖y-z.2‖ < 1/4 from ⟨y,hy,hyz⟩)⟩)
  rw [he]
  exact (MeasurableSet.iUnion hm).compl

omit [MeasurableSpace Ω] in
/-- Each Hamiltonian evaluation is measurable in the sigma-algebra of
the Poisson counts within its spatial neighborhood. -/
theorem measurable_trapHamiltonian_local (Q : TrapCountData d Ω)
    (K : TrapKernel d) {E : Set (Space d)} (hE : MeasurableSet E)
    (p x : Space d) (hx : Metric.ball x (3/8) ⊆ E) :
    @Measurable Ω ℝ (poissonSigma (fun ω i => Q.count ω i.1 i.2) E) inferInstance
      (fun ω => trapHamiltonian K (Q.points ω) p x) := by
  letI : MeasurableSpace Ω := poissonSigma (fun ω i => Q.count ω i.1 i.2) E
  have hm : Measurable (fun z : Ω × Space d =>
      K.φ (x-z.2)*trapMomentum (largestType (fun m => Q.points z.1 m ∩ E) z.2) p) :=
    ((K.smooth.continuous.comp (continuous_const.sub continuous_id)).measurable.comp measurable_snd).mul
      ((measurable_of_countable (fun m : ℕ => trapMomentum m p)).comp
        (measurable_restricted_largestType Q hE))
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Space d)))
  have he : (fun ω => trapHamiltonian K (Q.points ω) p x) =
      fun ω => ∫ y, K.φ (x-y)*trapMomentum (largestType (fun m => Q.points ω m ∩ E) y) p :=
    funext fun ω => trapHamiltonian_restrict K (Q.points ω) hx p
  rw [he]
  exact hi.measurable

omit [MeasurableSpace Ω] in
/-- The whole field restriction is dominated by the sigma-field of
the corresponding Poisson neighborhood. -/
theorem trap_restrictionSigma_le (Q : TrapCountData d Ω)
    (K : TrapKernel d) (E : Set (Space d)) :
    restrictionSigma (fun ω => trapHamiltonian K (Q.points ω)) E ≤
      poissonSigma (fun ω i => Q.count ω i.1 i.2) (trapNeighborhood E) := by
  apply iSup_le
  intro p
  apply iSup_le
  intro x
  rw [← measurable_iff_comap_le]
  exact measurable_trapHamiltonian_local Q K (trapNeighborhood_open E).measurableSet p x
    (fun y hy => mem_iUnion.mpr ⟨x,hy⟩)

theorem trap_range_bound {μ : Measure Ω} {intensity : ℕ → ℝ}
    (Q : TrapPoissonLaw (d := d) μ intensity) (K : TrapKernel d)
    (E F : Set (Space d)) (hsep : SeparatedBy (3/4) E F) :
    Indep (restrictionSigma (fun ω => trapHamiltonian K (Q.points ω)) E)
      (restrictionSigma (fun ω => trapHamiltonian K (Q.points ω)) F) μ := by
  have hind := Q.independent (trapNeighborhood E) (trapNeighborhood F)
    (trapNeighborhood_open E).measurableSet (trapNeighborhood_open F).measurableSet
    (trapNeighborhood_disjoint hsep)
  rw [Indep_iff] at hind ⊢
  intro A B hA hB
  exact hind A B (trap_restrictionSigma_le Q.toData K E _ hA)
    (trap_restrictionSigma_le Q.toData K F _ hB)

theorem trap_field_finiteRange {μ : Measure Ω} {intensity : ℕ → ℝ}
    (Q : TrapPoissonLaw (d := d) μ intensity) (K : TrapKernel d) :
    FiniteRangeDependence μ (fun ω => trapHamiltonian K (Q.points ω)) :=
  ⟨3/4,by norm_num,fun E F _ _ hsep => trap_range_bound Q K E F hsep⟩

/-- The field is jointly smooth samplewise, and measurable in the product
sigma-field of all Hamiltonian evaluations. -/
theorem trap_continuousRandomField {μ : Measure Ω} {intensity : ℕ → ℝ}
    (Q : TrapPoissonLaw (d := d) μ intensity) (K : TrapKernel d) :
    ContinuousRandomField (fun ω => trapHamiltonian K (Q.points ω)) := by
  refine ⟨?_,fun ω => (trapHamiltonian_contDiff K (Q.locallyBounded ω)).continuous⟩
  apply measurable_pi_lambda
  intro p
  apply measurable_pi_lambda
  intro x
  have hm := measurable_trapHamiltonian_local Q.toData K (E := univ) MeasurableSet.univ p x
    (subset_univ _)
  have hle : poissonSigma (fun ω (i : CountIndex d) => Q.count ω i.1 (i.2 : Set (Space d))) univ ≤ ‹MeasurableSpace Ω› := by
    apply iSup_le
    intro j
    exact measurable_iff_comap_le.mp (Q.count_measurable j.val.1 (j.val.2 : Set (Space d)) j.val.2.property)
  exact hm.mono hle le_rfl

end FiniteRange.HJ
