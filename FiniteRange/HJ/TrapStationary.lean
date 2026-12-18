import FiniteRange.HJ.TrapFieldLaw

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The points and counts shifted back by a spatial vector. -/
def shiftTrapPoints (ξ : TrapConfiguration d) (a : Space d) : TrapConfiguration d :=
  fun m => {x | x+a ∈ ξ m}

theorem shift_nearbyTypes (ξ : TrapConfiguration d) (a y : Space d) (R : ℝ) :
    nearbyTypes (shiftTrapPoints ξ a) y R = nearbyTypes ξ (y+a) R := by
  ext m
  constructor
  · rintro ⟨hm,z,hz,hzy⟩
    refine ⟨hm,z+a,hz,?_⟩
    simpa only [add_sub_add_right_eq_sub] using hzy
  · rintro ⟨hm,z,hz,hzy⟩
    refine ⟨hm,z-a,?_,?_⟩
    · change z-a+a ∈ ξ m
      rwa [sub_add_cancel]
    · rwa [show z-a-y=z-(y+a) by abel]

theorem shift_largestType (ξ : TrapConfiguration d) (a y : Space d) :
    largestType (shiftTrapPoints ξ a) y = largestType ξ (y+a) := by
  unfold largestType
  rw [shift_nearbyTypes]

omit [MeasurableSpace Ω] in
def TrapCountData.translate (Q : TrapCountData d Ω) (a : Space d) : TrapCountData d Ω where
  points := fun ω => shiftTrapPoints (Q.points ω) a
  count := fun ω m => Measure.map (fun x => x-a) (Q.count ω m)
  hit_count := by
    intro ω m B hB
    have hmap : Measurable (fun x : Space d => x-a) := measurable_id.sub measurable_const
    rw [Measure.map_apply hmap hB,Q.hit_count ω m _ (hmap hB)]
    constructor
    · rintro ⟨z,hz,hzB⟩
      refine ⟨z-a,?_,hzB⟩
      change z-a+a ∈ Q.points ω m
      rwa [sub_add_cancel]
    · rintro ⟨z,hz,hzB⟩
      refine ⟨z+a,hz,?_⟩
      change z+a-a ∈ B
      rwa [add_sub_cancel_right]
  locallyBounded := by
    intro ω y R
    rw [shift_nearbyTypes]
    exact Q.locallyBounded ω (y+a) R

/-- Translating the points translates the Hamiltonian, by translation
invariance of Lebesgue measure in the defining convolution. -/
theorem trapHamiltonian_translate (K : TrapKernel d) (ξ : TrapConfiguration d)
    (a p x : Space d) :
    trapHamiltonian K (shiftTrapPoints ξ a) p x = trapHamiltonian K ξ p (x+a) := by
  unfold trapHamiltonian
  simp_rw [shift_largestType]
  let f : Space d → ℝ := fun y => K.φ (x+a-y)*trapMomentum (largestType ξ y) p
  have he : (fun y => K.φ (x-y)*trapMomentum (largestType ξ (y+a)) p) =
      fun y => f (y+a) := by
    funext y
    simp [f,add_sub_add_right_eq_sub]
  rw [he]
  exact (measurePreserving_add_right (volume : Measure (Space d)) a).integral_comp (measurableEmbedding_addRight a) f

omit [MeasurableSpace Ω] in
def TrapCountData.sum (Q U : TrapCountData d Ω) : TrapCountData d (Ω ⊕ Ω) where
  points := Sum.elim Q.points U.points
  count := Sum.elim Q.count U.count
  hit_count := by
    intro ω m B hB
    cases ω with
    | inl ω => exact Q.hit_count ω m B hB
    | inr ω => exact U.hit_count ω m B hB
  locallyBounded := by
    intro ω
    cases ω with
    | inl ω => exact Q.locallyBounded ω
    | inr ω => exact U.locallyBounded ω

omit [MeasurableSpace Ω] in
theorem poissonSigma_le_comap (N : Ω → CountIndex d → ℝ≥0∞) (E : Set (Space d)) :
    poissonSigma N E ≤ MeasurableSpace.comap N inferInstance := by
  apply iSup_le
  intro i
  rw [← measurable_iff_comap_le]
  exact (measurable_pi_apply i.val).comp (measurable_iff_comap_le.mpr le_rfl)

/-- Stationarity of the complete smooth field follows from stationarity of
the full point process count law. The sum-space representation ensures that
both realizations are read by the same measurable field observable. -/
theorem trap_field_stationary {μ : Measure Ω} {intensity : ℕ → ℝ}
    (Q : TrapPoissonLaw (d := d) μ intensity) (K : TrapKernel d) :
    Stationary μ (fun ω => trapHamiltonian K (Q.points ω)) := by
  intro a
  let U := Q.toData.translate a
  let V := Q.toData.sum U
  let N : Ω ⊕ Ω → CountIndex d → ℝ≥0∞ := fun ω i => V.count ω i.1 i.2
  let m := MeasurableSpace.comap N inferInstance
  let H : Ω ⊕ Ω → Hamiltonian d := fun ω => trapHamiltonian K (V.points ω)
  have hH : @Measurable (Ω ⊕ Ω) (Hamiltonian d) m inferInstance H := by
    apply measurable_pi_lambda
    intro p
    apply measurable_pi_lambda
    intro x
    exact (measurable_trapHamiltonian_local V K (E := univ) MeasurableSet.univ p x
      (subset_univ _)).mono (poissonSigma_le_comap N _) le_rfl
  let F : Ω → Hamiltonian d := fun ω => trapHamiltonian K (Q.points ω)
  let G : Ω → Hamiltonian d := fun ω => trapHamiltonian K (U.points ω)
  have hG : G = fun ω p x => F ω p (x+a) := by
    funext ω p x
    exact trapHamiltonian_translate K (Q.points ω) a p x
  have hFm : Measurable F := (trap_continuousRandomField Q K).1
  have hGm : Measurable G := by
    rw [hG]
    apply measurable_pi_lambda
    intro p
    apply measurable_pi_lambda
    intro x
    have h₁ : Measurable (fun ω => F ω p) := (measurable_pi_apply p).comp hFm
    exact (measurable_pi_apply (x+a)).comp h₁
  have hN₁ : Measurable (fun ω => N (Sum.inl ω)) := by
    apply measurable_pi_lambda
    intro i
    exact Q.count_measurable i.1 i.2 i.2.property
  have heN : (fun ω i => N (Sum.inr ω) i) = fun ω (i : CountIndex d) =>
      Q.count ω i.1 ((fun x => x-a) ⁻¹' (i.2 : Set (Space d))) := by
    funext ω i
    exact Measure.map_apply (measurable_id.sub measurable_const) i.2.property
  have hN₂ : Measurable (fun ω => N (Sum.inr ω)) := by
    rw [heN]
    apply measurable_pi_lambda
    intro i
    exact Q.count_measurable i.1 _ ((measurable_id.sub measurable_const) i.2.property)
  have hcount : Measure.map (fun ω => N (Sum.inr ω)) μ =
      Measure.map (fun ω => N (Sum.inl ω)) μ := by
    rw [heN]
    exact Q.stationary_counts a
  change Measure.map (fun ω p x => F ω p (x+a)) μ = Measure.map F μ
  rw [← hG]
  apply Measure.ext
  intro A hA
  obtain ⟨B,hB,heB⟩ := MeasurableSpace.measurableSet_comap.mp (hH hA)
  rw [Measure.map_apply hGm hA,Measure.map_apply hFm hA]
  have he₁ : F ⁻¹' A = (fun ω => N (Sum.inl ω)) ⁻¹' B := by
    ext ω
    change H (Sum.inl ω) ∈ A ↔ N (Sum.inl ω) ∈ B
    exact (Set.ext_iff.mp heB (Sum.inl ω)).symm
  have he₂ : G ⁻¹' A = (fun ω => N (Sum.inr ω)) ⁻¹' B := by
    ext ω
    change H (Sum.inr ω) ∈ A ↔ N (Sum.inr ω) ∈ B
    exact (Set.ext_iff.mp heB (Sum.inr ω)).symm
  rw [he₁,he₂,← Measure.map_apply hN₁ hB,← Measure.map_apply hN₂ hB,hcount]

end FiniteRange.HJ
