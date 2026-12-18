import FiniteRange.HJ.LocalLaw

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory Metric

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Spatial translation carries each normalized witness to a witness
about the translated center, since its argument is the displacement. -/
theorem translated_contactAt {S : Evolution d} (hadd : AddsConstants S)
    (a y q : Space d) (M P R v c : ℝ) :
    ContactAt (affineDecrease (translatedEvolution S a)) M P R v c q y ↔
      ContactAt (affineDecrease S) M P R v c q (y+a) := by
  have he : ∀ ξ h z, ‖ξ‖ ≤ P → 0 < h → ‖z‖+M*h ≤ R →
      affineDecrease (translatedEvolution S a) h (y+z) ξ =
        affineDecrease S h (y+a+z) ξ := by
    intro ξ h z hξ hh hz
    rw [translated_affineDecrease hadd hh.le,show y+z+a=y+a+z by abel]
  constructor <;> rintro ⟨w,hw0,hLip,hbase,htest⟩
  · refine ⟨w,hw0,hLip,hbase,?_⟩
    intro ξ h z hξ hh hz
    rw [← he ξ h z hξ hh hz]
    exact htest ξ h z hξ hh hz
  · refine ⟨w,hw0,hLip,hbase,?_⟩
    intro ξ h z hξ hh hz
    rw [he ξ h z hξ hh hz]
    exact htest ξ h z hξ hh hz

/-- The upper excursion over a compact spatial ball is measurable in the
doubled restriction. The maximum itself is a Lipschitz functional of the
restricted field by D3. -/
theorem measurable_slope_event {K : Type*} [MetricSpace K] [CompactSpace K]
    [SecondCountableTopology K] (F : Ω → C(K,ℝ))
    (hF : ∀ z : K, Measurable (fun ω => F ω z))
    (b : Ω → Space d → ℝ) (hb : ∀ ω, Continuous (b ω))
    {R c : ℝ} (hR : 0 ≤ R) (a : Space d)
    (hpert : ∀ ω ω' x, ‖x-a‖ ≤ R → |b ω x-b ω' x| ≤ dist (F ω) (F ω')) :
    MeasurableSet {ω | ∃ x : Space d, ‖x-a‖ ≤ R ∧ c ≤ b ω x} := by
  let B := Metric.closedBall a R
  have hB : IsCompact B := isCompact_closedBall _ _
  have hn : B.Nonempty := ⟨a,by simp [B,Metric.mem_closedBall,hR]⟩
  choose x hx hmax using fun ω => hB.exists_isMaxOn hn (hb ω).continuousOn
  let G : Ω → ℝ := fun ω => b ω (x ω)
  have hG : ∀ ω ω', |G ω-G ω'| ≤ dist (F ω) (F ω') := by
    intro ω ω'
    have h₁ : b ω' (x ω) ≤ b ω' (x ω') := hmax ω' (hx ω)
    have h₂ : b ω (x ω') ≤ b ω (x ω) := hmax ω (hx ω')
    have h₃ := abs_le.mp (hpert ω ω' (x ω) (by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hx ω))
    have h₄ := abs_le.mp (hpert ω ω' (x ω') (by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hx ω'))
    exact abs_le.mpr ⟨by dsimp [G]; linarith [h₂,h₄.1],by dsimp [G]; linarith [h₁,h₃.2]⟩
  have hg := measurable_restriction_functional F hF G hG
  have he : {ω | ∃ x : Space d, ‖x-a‖ ≤ R ∧ c ≤ b ω x} = G ⁻¹' Ici c := by
    ext ω
    constructor
    · rintro ⟨y,hy,hcy⟩
      exact hcy.trans (hmax ω (by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hy))
    · intro h
      exact ⟨x ω,by simpa [B,Metric.mem_closedBall,dist_eq_norm] using hx ω,h⟩
  rw [he]
  exact hg measurableSet_Ici

/-- Transfer of both compact events under field stationarity using one
common pair of original and translated environments. -/
theorem affine_compact_events_stationary (X3 : ConeComparisonX3 d)
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H) {μ : Measure Ω}
    (hstat : Stationary μ H) (S : Ω → Evolution d)
    {P L P' M R C v c : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP' : L ≤ P')
    (hM : 0 < M) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hLipH : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |H ω p y-H ω q y| ≤ M*‖p-q‖)
    (θ : Modulus) (hmod : ∀ ω y z p, ‖p‖ ≤ P' →
      |H ω p y-H ω p z| ≤ θ ‖y-z‖)
    (hsol : ∀ ω, SolvesCauchy (H ω) (S ω))
    (hadd : ∀ ω, AddsConstants (S ω))
    (hspace : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (S ω t (plane p)))
    (hbspace : ∀ ω t x y p, 0 < t → ‖p‖ ≤ P →
      |affineDecrease (S ω) t x p-affineDecrease (S ω) t y p| ≤ C*‖x-y‖/t)
    (a q : Space d) (hq : ‖q‖ ≤ P) {s : ℝ} (hs : 0 < s) (hRs : R = M*s) :
    μ.real {ω | ∃ y : Space d, dist y a ≤ R ∧ ContactAt
      (affineDecrease (S ω)) M P R v c q y} =
    μ.real {ω | ∃ y : Space d, dist y 0 ≤ R ∧ ContactAt
      (affineDecrease (S ω)) M P R v c q y} ∧
    μ.real {ω | ∃ y : Space d, dist y a ≤ R ∧ c ≤ affineDecrease (S ω) s y q} =
    μ.real {ω | ∃ y : Space d, dist y 0 ≤ R ∧ c ≤ affineDecrease (S ω) s y q} := by
  let F : Ω ⊕ Ω → Hamiltonian d := Sum.elim H (fun ω => translatedHamiltonian (H ω) a)
  let U : Ω ⊕ Ω → Evolution d := Sum.elim S (fun ω => translatedEvolution (S ω) a)
  let m := MeasurableSpace.comap F inferInstance
  have hF : @ContinuousRandomField d (Ω ⊕ Ω) m F := sum_translatedField_continuous hH a
  have hFu : ∀ ω, SolvesCauchy (F ω) (U ω) := by
    intro ω
    cases ω with
    | inl ω => exact hsol ω
    | inr ω => exact translatedEvolution_solves (hsol ω) a
  have hLip : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |F ω p y-F ω q y| ≤ M*‖p-q‖ := by
    intro ω y p q hp hq
    cases ω with
    | inl ω => exact hLipH ω y p q hp hq
    | inr ω => exact hLipH ω (y+a) p q hp hq
  have hmod' : ∀ ω y z p, ‖p‖ ≤ P' →
      |F ω p y-F ω p z| ≤ θ ‖y-z‖ := by
    intro ω y z p hp
    cases ω with
    | inl ω => exact hmod ω y z p hp
    | inr ω =>
      change |H ω p (y+a)-H ω p (z+a)| ≤ θ ‖y-z‖
      simpa only [add_sub_add_right_eq_sub] using hmod ω (y+a) (z+a) p hp
  have hspace' : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (U ω t (plane p)) := by
    intro ω p hp t ht
    cases ω with
    | inl ω => exact hspace ω p hp t ht
    | inr ω =>
      have hplane : (fun y => plane p (y-a)) = fun y => plane p y+(-plane p a) := by
        funext y
        rw [← plane_sub,sub_eq_add_neg]
      intro y z
      change |S ω t (fun y => plane p (y-a)) (y+a)-S ω t (fun y => plane p (y-a)) (z+a)| ≤ _
      rw [hplane, hadd ω t ht _ (spatialLipschitz_uniformContinuous hP (plane_lipschitz hp))]
      simpa only [add_sub_add_right_eq_sub] using
        spatialLipschitz_add_const (hspace ω p hp t ht) (-plane p a) (y+a) (z+a)
  have hbspace' : ∀ ω t x y p, 0 < t → ‖p‖ ≤ P →
      |affineDecrease (U ω) t x p-affineDecrease (U ω) t y p| ≤ C*‖x-y‖/t := by
    intro ω t x y p ht hp
    cases ω with
    | inl ω => exact hbspace ω t x y p ht hp
    | inr ω =>
      change |affineDecrease (translatedEvolution (S ω) a) t x p-
        affineDecrease (translatedEvolution (S ω) a) t y p| ≤ _
      rw [translated_affineDecrease (hadd ω) ht.le,translated_affineDecrease (hadd ω) ht.le]
      simpa only [add_sub_add_right_eq_sub] using hbspace ω t (x+a) (y+a) p ht hp
  let E := {ω : Ω ⊕ Ω | ∃ y : Space d, ‖y-0‖ ≤ R ∧
    ContactAt (affineDecrease (U ω)) M P R v c q y}
  have hE : MeasurableSet[m] E := restrictionSigma_le_field_comap F _ _
      (@measurable_affineContact_restriction d (Ω ⊕ Ω) m X3 F hF U P L P' M R C v c
        hP hL hLP' hM hR hC hLip θ hmod' hFu hspace' hbspace' 0 q)
  have hEl : Sum.inl ⁻¹' E =
      {ω | ∃ y : Space d, dist y 0 ≤ R ∧ ContactAt (affineDecrease (S ω)) M P R v c q y} := by
    ext ω
    simp [E,U,dist_eq_norm]
  have hEr : Sum.inr ⁻¹' E =
      {ω | ∃ y : Space d, dist y a ≤ R ∧ ContactAt (affineDecrease (S ω)) M P R v c q y} := by
    ext ω
    change (∃ y : Space d, ‖y-0‖ ≤ R ∧ ContactAt
      (affineDecrease (translatedEvolution (S ω) a)) M P R v c q y) ↔ _
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨y+a,by simpa [dist_eq_norm] using hy,
        (translated_contactAt (hadd ω) a y q M P R v c).mp h⟩
    · rintro ⟨y,hy,h⟩
      refine ⟨y-a,by simpa [dist_eq_norm] using hy,?_⟩
      apply (translated_contactAt (hadd ω) a (y-a) q M P R v c).mpr
      rwa [sub_add_cancel]
  have heq := measure_eq_of_sum_field_event hH.1 (translatedField_measurable hH a)
    (hstat a).symm hE
  rw [hEl,hEr] at heq
  constructor
  · exact congrArg ENNReal.toReal heq.symm
  let b := fun ω : Ω ⊕ Ω => fun x => affineDecrease (U ω) s x q
  let W := {ω : Ω ⊕ Ω | ∃ y : Space d, ‖y-0‖ ≤ R ∧ c ≤ b ω y}
  let F' := restrictedField F hF P' (2*R) 0
  have hball : ∀ y : Space d, ‖y-0‖ ≤ R →
      Metric.closedBall y (M*s) ⊆ Metric.closedBall 0 (2*R) := by
    intro y hy z hz
    rw [Metric.mem_closedBall,dist_eq_norm] at hz ⊢
    have hh := norm_add_le (z-y) (y-0)
    rw [show z-y+(y-0)=z-0 by abel] at hh
    linarith
  have hbcont : ∀ ω, Continuous (b ω) := by
    intro ω
    have hbs : SpatialLipschitz (C/s) (b ω) := by
      intro x y
      have h := hbspace' ω s x y q hs hq
      simpa [b,div_mul_eq_mul_div,mul_comm] using h
    exact (spatialLipschitz_uniformContinuous (div_nonneg hC hs.le) hbs).continuous
  have hW : MeasurableSet[m] W := by
    apply restrictionSigma_le_field_comap F (Metric.closedBall 0 (2*R))
    apply @measurable_slope_event d (Ω ⊕ Ω) (restrictionSigma F (Metric.closedBall 0 (2*R)))
      (FieldDomain d P' (2*R)) _ _ _ F' (measurable_restrictedField_eval F hF P' _ _) b hbcont R c hR 0
    intro ω ω' x hx
    exact affineDecrease_restriction_bound X3 hF U hP hL hLP' hM hLip θ hmod' hFu hspace'
      0 ω ω' hs hq (hball x hx)
  have hWl : Sum.inl ⁻¹' W =
      {ω | ∃ y : Space d, dist y 0 ≤ R ∧ c ≤ affineDecrease (S ω) s y q} := by
    ext ω
    simp [W,b,U,dist_eq_norm]
  have hWr : Sum.inr ⁻¹' W =
      {ω | ∃ y : Space d, dist y a ≤ R ∧ c ≤ affineDecrease (S ω) s y q} := by
    ext ω
    change (∃ y : Space d, ‖y-0‖ ≤ R ∧ c ≤
      affineDecrease (translatedEvolution (S ω) a) s y q) ↔ _
    constructor
    · rintro ⟨y,hy,h⟩
      rw [translated_affineDecrease (hadd ω) hs.le] at h
      exact ⟨y+a,by simpa [dist_eq_norm] using hy,h⟩
    · rintro ⟨y,hy,h⟩
      refine ⟨y-a,by simpa [dist_eq_norm] using hy,?_⟩
      rw [translated_affineDecrease (hadd ω) hs.le,sub_add_cancel]
      exact h
  have hweq := measure_eq_of_sum_field_event hH.1 (translatedField_measurable hH a)
    (hstat a).symm hW
  rw [hWl,hWr] at hweq
  exact congrArg ENNReal.toReal hweq.symm

end FiniteRange.HJ
