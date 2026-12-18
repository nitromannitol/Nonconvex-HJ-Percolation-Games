import FiniteRange.HJ.AffineRestriction
import FiniteRange.HJ.Symmetries

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Metric

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A7 contact events are measurable in the doubled radius restriction. -/
theorem measurable_affineContact_restriction (X3 : ConeComparisonX3 d)
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H) (S : Ω → Evolution d)
    {P L P' M R C v c : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP' : L ≤ P')
    (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hLipH : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |H ω p y-H ω q y| ≤ M*‖p-q‖)
    (θ : Modulus) (hmod : ∀ ω y z p, ‖p‖ ≤ P' →
      |H ω p y-H ω p z| ≤ θ ‖y-z‖)
    (hsol : ∀ ω, SolvesCauchy (H ω) (S ω))
    (hspace : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (S ω t (plane p)))
    (hbspace : ∀ ω t x y p, 0 < t → ‖p‖ ≤ P →
      |affineDecrease (S ω) t x p-affineDecrease (S ω) t y p| ≤ C*‖x-y‖/t)
    (a q : Space d) :
    MeasurableSet[restrictionSigma H (Metric.closedBall a (2*R))]
      {ω | ∃ y : Space d, ‖y-a‖ ≤ R ∧ ContactAt
        (affineDecrease (S ω)) M P R v c q y} := by
  let F := restrictedField H hH P' (2*R) a
  have hpert : ∀ ω ω' (t : ℝ) (x p : Space d), 0 < t → ‖p‖ ≤ P →
      Metric.closedBall x (M*t) ⊆ Metric.closedBall a (2*R) →
      |affineDecrease (S ω) t x p-affineDecrease (S ω') t x p| ≤ dist (F ω) (F ω') :=
    fun ω ω' t x p ht hp hb => affineDecrease_restriction_bound X3 hH S hP hL hLP' hM
      hLipH θ hmod hsol hspace a ω ω' ht hp hb
  exact @measurable_contact_of_restrictions d Ω
    (restrictionSigma H (Metric.closedBall a (2*R))) (FieldDomain d P' (2*R))
    _ _ _ F (measurable_restrictedField_eval H hH P' (2*R) a)
    (fun ω => affineDecrease (S ω)) M P R v c C hM.le hP hR hC a q hpert hbspace

omit [MeasurableSpace Ω] in
theorem restrictionSigma_le_field_comap (H : Ω → Hamiltonian d) (E : Set (Space d)) :
    restrictionSigma H E ≤ MeasurableSpace.comap H inferInstance := by
  apply iSup_le
  intro p
  apply iSup_le
  intro x
  rw [← measurable_iff_comap_le]
  exact ((measurable_pi_apply (x : Space d)).comp (measurable_pi_apply p)).comp
    (show @Measurable Ω (Hamiltonian d) (MeasurableSpace.comap H inferInstance) inferInstance H
      from measurable_iff_comap_le.mpr le_rfl)

/-- A common measurable observable of the field has the same probability
under two realizations with identical field laws. The sum space is used
only to express one shared measurable preimage. -/
theorem measure_eq_of_sum_field_event {F G : Ω → Hamiltonian d} {μ : Measure Ω}
    (hF : Measurable F) (hG : Measurable G) (hlaw : Measure.map F μ = Measure.map G μ)
    {E : Set (Ω ⊕ Ω)}
    (hE : MeasurableSet[MeasurableSpace.comap (Sum.elim F G) inferInstance] E) :
    μ (Sum.inl ⁻¹' E) = μ (Sum.inr ⁻¹' E) := by
  obtain ⟨A,hA,he⟩ := MeasurableSpace.measurableSet_comap.mp hE
  rw [← he]
  change μ (F ⁻¹' A) = μ (G ⁻¹' A)
  rw [← Measure.map_apply hF hA, ← Measure.map_apply hG hA, hlaw]

theorem translatedField_measurable {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H)
    (a : Space d) :
    Measurable (fun ω => translatedHamiltonian (H ω) a) := by
  apply measurable_pi_lambda
  intro p
  apply measurable_pi_lambda
  intro x
  exact ((measurable_pi_apply (x+a)).comp (measurable_pi_apply p)).comp hH.1

/-- A translated realization and the original field have a common continuous
representation on the sum space, and its evaluation map is measurable in
the full pointwise field sigma-algebra. -/
theorem sum_translatedField_continuous {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H)
    (a : Space d) :
    @ContinuousRandomField d (Ω ⊕ Ω)
      (MeasurableSpace.comap (Sum.elim H (fun ω => translatedHamiltonian (H ω) a)) inferInstance)
      (Sum.elim H (fun ω => translatedHamiltonian (H ω) a)) := by
  refine ⟨measurable_iff_comap_le.mpr le_rfl, ?_⟩
  intro ω
  cases ω with
  | inl ω => exact hH.2 ω
  | inr ω =>
    exact (hH.2 ω).comp (continuous_fst.prodMk (continuous_snd.add continuous_const))

/-- A1 stationarity of the single-slope affine decrease, on every Borel
event, derived from stationarity of the Hamiltonian rather than a
measure-preserving environment action. -/
theorem affineDecrease_stationary (X3 : ConeComparisonX3 d)
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H) {μ : Measure Ω}
    (hstat : Stationary μ H) (S : Ω → Evolution d)
    {P L P' M : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP' : L ≤ P') (hM : 0 < M)
    (hLipH : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |H ω p y-H ω q y| ≤ M*‖p-q‖)
    (θ : Modulus) (hmod : ∀ ω y z p, ‖p‖ ≤ P' →
      |H ω p y-H ω p z| ≤ θ ‖y-z‖)
    (hsol : ∀ ω, SolvesCauchy (H ω) (S ω))
    (hadd : ∀ ω, AddsConstants (S ω))
    (hspace : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (S ω t (plane p)))
    (x p : Space d) (hp : ‖p‖ ≤ P) {t : ℝ} (ht : 0 < t) (A : Set ℝ)
    (hA : MeasurableSet A) :
    μ {ω | affineDecrease (S ω) t x p ∈ A} =
      μ {ω | affineDecrease (S ω) t 0 p ∈ A} := by
  let F : Ω ⊕ Ω → Hamiltonian d := Sum.elim H (fun ω => translatedHamiltonian (H ω) x)
  let U : Ω ⊕ Ω → Evolution d := Sum.elim S (fun ω => translatedEvolution (S ω) x)
  let m := MeasurableSpace.comap F inferInstance
  have hF : @ContinuousRandomField d (Ω ⊕ Ω) m F := sum_translatedField_continuous hH x
  have hFu : ∀ ω, SolvesCauchy (F ω) (U ω) := by
    intro ω
    cases ω with
    | inl ω => exact hsol ω
    | inr ω => exact translatedEvolution_solves (hsol ω) x
  have hLip : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |F ω p y-F ω q y| ≤ M*‖p-q‖ := by
    intro ω y p q hp hq
    cases ω with
    | inl ω => exact hLipH ω y p q hp hq
    | inr ω => exact hLipH ω (y+x) p q hp hq
  have hmod' : ∀ ω y z p, ‖p‖ ≤ P' →
      |F ω p y-F ω p z| ≤ θ ‖y-z‖ := by
    intro ω y z p hp
    cases ω with
    | inl ω => exact hmod ω y z p hp
    | inr ω =>
      change |H ω p (y+x)-H ω p (z+x)| ≤ θ ‖y-z‖
      simpa only [add_sub_add_right_eq_sub] using hmod ω (y+x) (z+x) p hp
  have hspace' : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (U ω t (plane p)) := by
    intro ω p hp t ht
    cases ω with
    | inl ω => exact hspace ω p hp t ht
    | inr ω =>
      have hplane : (fun y => plane p (y-x)) = fun y => plane p y+(-plane p x) := by
        funext y
        rw [← plane_sub,sub_eq_add_neg]
      intro y z
      change |S ω t (fun y => plane p (y-x)) (y+x)-S ω t (fun y => plane p (y-x)) (z+x)| ≤ _
      rw [hplane, hadd ω t ht _ (spatialLipschitz_uniformContinuous hP (plane_lipschitz hp))]
      simpa only [add_sub_add_right_eq_sub] using
        spatialLipschitz_add_const (hspace ω p hp t ht) (-plane p x) (y+x) (z+x)
  let E := {ω : Ω ⊕ Ω | affineDecrease (U ω) t 0 p ∈ A}
  have hE : MeasurableSet[m] E :=
    restrictionSigma_le_field_comap F _ _
      ((@measurable_affineDecrease_restriction d (Ω ⊕ Ω) m X3 F hF U P L P' M
        hP hL hLP' hM hLip θ hmod' hFu hspace' 0 p hp t ht) hA)
  have hlaw := measure_eq_of_sum_field_event hH.1 (translatedField_measurable hH x)
    (hstat x).symm hE
  have hl : Sum.inl ⁻¹' E = {ω | affineDecrease (S ω) t 0 p ∈ A} := rfl
  have hr : Sum.inr ⁻¹' E = {ω | affineDecrease (S ω) t x p ∈ A} := by
    ext ω
    change affineDecrease (translatedEvolution (S ω) x) t 0 p ∈ A ↔ _
    rw [translated_affineDecrease (hadd ω) ht.le,zero_add]
    rfl
  rw [hl,hr] at hlaw
  exact hlaw.symm

end FiniteRange.HJ
