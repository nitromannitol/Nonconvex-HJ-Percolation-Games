import FiniteRange.HJ.ContactCompact
import FiniteRange.HJ.FinitePropagation

noncomputable section

namespace FiniteRange.HJ

open Set Metric MeasureTheory
open scoped NNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Compact momentum and centered spatial restrictions. -/
abbrev FieldDomain (d : ℕ) (P R : ℝ) := NormBall d P × NormBall d R

/-- The continuous restricted field on the compact observation product. -/
def restrictedField (H : Ω → Hamiltonian d) (hH : ContinuousRandomField H)
    (P R : ℝ) (a : Space d) (ω : Ω) : C(FieldDomain d P R, ℝ) :=
  ⟨fun z => H ω z.1 (a+(z.2 : Space d)),
    (hH.2 ω).comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)))⟩

theorem measurable_restrictedField_eval (H : Ω → Hamiltonian d)
    (hH : ContinuousRandomField H) (P R : ℝ) (a : Space d) (z : FieldDomain d P R) :
    @Measurable Ω ℝ (restrictionSigma H (Metric.closedBall a R)) inferInstance
      (fun ω => restrictedField H hH P R a ω z) := by
  apply measurable_restriction_eval H (z.1 : Space d)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  exact z.2.property

/-- Sup distance of restrictions bounds each Hamiltonian difference in the
compact momentum-position product. -/
theorem restrictedField_pointwise (H : Ω → Hamiltonian d) (hH : ContinuousRandomField H)
    {P R : ℝ} {a x p : Space d} (hp : ‖p‖ ≤ P) (hx : x ∈ Metric.closedBall a R)
    (ω ω' : Ω) :
    |H ω p x-H ω' p x| ≤
      dist (restrictedField H hH P R a ω) (restrictedField H hH P R a ω') := by
  have hx' : ‖x-a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  let z : FieldDomain d P R := (⟨p,hp⟩,⟨x-a,hx'⟩)
  have h := ContinuousMap.dist_apply_le_dist
    (f := restrictedField H hH P R a ω) (g := restrictedField H hH P R a ω') z
  change dist (H ω p (a+(x-a))) (H ω' p (a+(x-a))) ≤ _ at h
  rw [show a+(x-a)=x by abel, Real.dist_eq] at h
  exact h

/-- The finite-propagation perturbation estimate expressed directly by the
sup distance of two compact restrictions. -/
theorem affineDecrease_restriction_bound (X3 : ConeComparisonX3 d)
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H) (S : Ω → Evolution d)
    {P L P' M R : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP' : L ≤ P') (hM : 0 < M)
    (hLipH : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |H ω p y-H ω q y| ≤ M*‖p-q‖)
    (θ : Modulus) (hmod : ∀ ω y z p, ‖p‖ ≤ P' →
      |H ω p y-H ω p z| ≤ θ ‖y-z‖)
    (hsol : ∀ ω, SolvesCauchy (H ω) (S ω))
    (hspace : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (S ω t (plane p)))
    (a : Space d) (ω ω' : Ω) {t : ℝ} (ht : 0 < t) {x p : Space d} (hp : ‖p‖ ≤ P)
    (hball : Metric.closedBall x (M*t) ⊆ Metric.closedBall a R) :
    |affineDecrease (S ω) t x p-affineDecrease (S ω') t x p| ≤
      dist (restrictedField H hH P' R a ω) (restrictedField H hH P' R a ω') := by
  apply affineDecrease_hamiltonian_bound ht x p
  exact cone_perturbation X3 hP hL hLP' hM ht (hH.2 ω') (hLipH ω') θ (hmod ω')
    (hsol ω) (hsol ω') (plane_lipschitz hp) (plane_lipschitz hp)
    (hspace ω p hp) (hspace ω' p hp) x (fun _ _ => rfl)
    (fun y hy q hq => restrictedField_pointwise H hH hq (hball hy) ω ω')

/-- D3, individual affine decrease measurable in its own closed
spatial domain-of-dependence sigma-field. The hypotheses are the exact
uniform cone estimates and Cauchy evolutions above. -/
theorem measurable_affineDecrease_restriction (X3 : ConeComparisonX3 d)
    {H : Ω → Hamiltonian d} (hH : ContinuousRandomField H) (S : Ω → Evolution d)
    {P L P' M : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hLP' : L ≤ P') (hM : 0 < M)
    (hLipH : ∀ ω y p q, ‖p‖ ≤ P' → ‖q‖ ≤ P' →
      |H ω p y-H ω q y| ≤ M*‖p-q‖)
    (θ : Modulus) (hmod : ∀ ω y z p, ‖p‖ ≤ P' →
      |H ω p y-H ω p z| ≤ θ ‖y-z‖)
    (hsol : ∀ ω, SolvesCauchy (H ω) (S ω))
    (hspace : ∀ ω p, ‖p‖ ≤ P → ∀ t ≥ 0, SpatialLipschitz L (S ω t (plane p)))
    (x p : Space d) (hp : ‖p‖ ≤ P) {t : ℝ} (ht : 0 < t) :
    @Measurable Ω ℝ (restrictionSigma H (Metric.closedBall x (M*t))) inferInstance
      (fun ω => affineDecrease (S ω) t x p) := by
  let F := restrictedField H hH P' (M*t) x
  let G := fun ω => affineDecrease (S ω) t x p
  have hm : ∀ z : FieldDomain d P' (M*t),
      @Measurable Ω ℝ (restrictionSigma H (Metric.closedBall x (M*t))) inferInstance
        (fun ω => F ω z) :=
    measurable_restrictedField_eval H hH P' (M*t) x
  have hg : ∀ ω ω', |G ω-G ω'| ≤ dist (F ω) (F ω') :=
    fun ω ω' => affineDecrease_restriction_bound X3 hH S hP hL hLP' hM
      hLipH θ hmod hsol hspace x ω ω' ht hp (subset_refl _)
  exact @measurable_restriction_functional
    (FieldDomain d P' (M*t)) Ω _ _ _ (restrictionSigma H (Metric.closedBall x (M*t))) F hm G hg

/-- Agreement of local affine tests preserves the contact event. -/
theorem contactAt_congr_local {b b' : ℝ → Space d → Space d → ℝ}
    {M P R v c : ℝ} {q y : Space d}
    (he : ∀ ξ h z, ‖ξ‖ ≤ P → 0 < h → ‖z‖+M*h ≤ R →
      b h (y+z) ξ = b' h (y+z) ξ) :
    ContactAt b M P R v c q y ↔ ContactAt b' M P R v c q y := by
  constructor <;> rintro ⟨w,hw0,hL,hbase,htest⟩
  · refine ⟨w,hw0,hL,hbase,?_⟩
    intro ξ h z hξ hh hz
    rw [← he ξ h z hξ hh hz]
    exact htest ξ h z hξ hh hz
  · refine ⟨w,hw0,hL,hbase,?_⟩
    intro ξ h z hξ hh hz
    rw [he ξ h z hξ hh hz]
    exact htest ξ h z hξ hh hz

/-- A7 measurability using actual relative closed projection and the
restriction perturbation estimate. The momentum and time tests are
arbitrary, not just a fixed countable mesh. -/
theorem measurable_contact_of_restrictions {K : Type*} [MetricSpace K] [CompactSpace K]
    [SecondCountableTopology K] (F : Ω → C(K,ℝ))
    (hF : ∀ z : K, Measurable (fun ω => F ω z))
    (b : Ω → ℝ → Space d → Space d → ℝ)
    {M P R v c C : ℝ} (hM : 0 ≤ M) (hP : 0 ≤ P) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (a q : Space d)
    (hpert : ∀ ω ω' (t : ℝ) (x p : Space d), 0 < t → ‖p‖ ≤ P →
      Metric.closedBall x (M*t) ⊆ Metric.closedBall a (2*R) →
      |b ω t x p-b ω' t x p| ≤ dist (F ω) (F ω'))
    (hspace : ∀ ω t x y p, 0 < t → ‖p‖ ≤ P →
      |b ω t x p-b ω t y p| ≤ C*‖x-y‖/t) :
    MeasurableSet {ω | ∃ y : Space d, ‖y-a‖ ≤ R ∧ ContactAt (b ω) M P R v c q y} := by
  let Z := Set.range F
  choose rep hrep using fun f : Z => f.property
  let b' : Z → ℝ → Space d → Space d → ℝ := fun f => b (rep f)
  have hball : ∀ (y z : Space d) (t : ℝ), ‖y‖ ≤ R → ‖z‖+M*t ≤ R →
      Metric.closedBall (a+y+z) (M*t) ⊆ Metric.closedBall a (2*R) := by
    intro y z t hy hz x hx
    have hx' : ‖x-(a+y+z)‖ ≤ M*t := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_closedBall,dist_eq_norm]
    have h1 := norm_add_le (x-(a+y+z)) (y+z)
    rw [show x-(a+y+z)+(y+z)=x-a by abel] at h1
    linarith [norm_add_le y z]
  have hb' : ∀ ξ h z, ‖ξ‖ ≤ P → 0 < h → ‖z‖+M*h ≤ R →
      Continuous (fun zz : Z × NormBall d R => b' zz.1 h (a+(zz.2 : Space d)+z) ξ) := by
    intro ξ h z hξ hh hz
    have hLip : LipschitzWith (⟨1+C/h, by positivity⟩ : ℝ≥0)
        (fun zz : Z × NormBall d R => b' zz.1 h (a+(zz.2 : Space d)+z) ξ) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      let x' := a+(x.2 : Space d)+z
      let y' := a+(y.2 : Space d)+z
      change dist (b (rep x.1) h x' ξ) (b (rep y.1) h y' ξ) ≤ (1+C/h)*dist x y
      rw [Real.dist_eq]
      have hf := hpert (rep x.1) (rep y.1) h x' ξ hh hξ (hball x.2 z h x.2.property hz)
      rw [hrep,hrep] at hf
      have hs := hspace (rep y.1) h x' y' ξ hh hξ
      have hxy : ‖x'-y'‖ = dist x.2 y.2 := by
        change ‖a+(x.2 : Space d)+z-(a+(y.2 : Space d)+z)‖ =
          dist (x.2 : Space d) (y.2 : Space d)
        rw [show a+(x.2 : Space d)+z-(a+(y.2 : Space d)+z) =
          (x.2 : Space d)-(y.2 : Space d) by abel, dist_eq_norm]
      rw [hxy] at hs
      have hd₁ : dist x.1 y.1 ≤ dist x y := by change _ ≤ max _ _; exact le_max_left _ _
      have hd₂ : dist x.2 y.2 ≤ dist x y := by change _ ≤ max _ _; exact le_max_right _ _
      calc
        _ ≤ |b (rep x.1) h x' ξ-b (rep y.1) h x' ξ|+
            |b (rep y.1) h x' ξ-b (rep y.1) h y' ξ| := abs_sub_le _ _ _
        _ ≤ dist x.1 y.1 + C*dist x.2 y.2/h := add_le_add hf hs
        _ ≤ dist x y + C*dist x y/h := add_le_add hd₁
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd₂ hC) hh.le)
        _ = _ := by ring
    exact hLip.continuous
  let A : Set Z := {f | ∃ y : Space d, ‖y-a‖ ≤ R ∧ ContactAt (b' f) M P R v c q y}
  have hA : IsClosed A := contact_centers_closed b' hP hR hM q a hb'
  have hmeas := measurable_restriction_closed_event F hF hA
  have heq : {ω | ∃ y : Space d, ‖y-a‖ ≤ R ∧ ContactAt (b ω) M P R v c q y} =
      {ω | (⟨F ω,ω,rfl⟩ : Z) ∈ A} := by
    ext ω
    have hlocal : ∀ y, ‖y-a‖ ≤ R → (ContactAt (b ω) M P R v c q y ↔
        ContactAt (b' (⟨F ω,ω,rfl⟩ : Z)) M P R v c q y) := by
      intro y hy
      apply contactAt_congr_local
      intro ξ h z hξ hh hz
      have he := hpert ω (rep (⟨F ω,ω,rfl⟩ : Z)) h (y+z) ξ hh hξ (by
        have hh' := hball (y-a) z h hy hz
        rwa [show a+(y-a)+z=y+z by abel] at hh')
      rw [hrep,dist_self] at he
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))
    constructor
    · rintro ⟨y,hy,hc⟩
      exact ⟨y,hy,(hlocal y hy).mp hc⟩
    · rintro ⟨y,hy,hc⟩
      exact ⟨y,hy,(hlocal y hy).mpr hc⟩
  rw [heq]
  exact hmeas

end FiniteRange.HJ
