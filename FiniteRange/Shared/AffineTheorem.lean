import FiniteRange.Shared.TangentLimit
import FiniteRange.HJ.Symmetries

/-! G0, G8 and G9. Construct the deterministic effective function and derive
the estimates at every order, including the one event for all affine data.
Only the original lower barriers are used to establish growth. -/
open MeasureTheory Filter
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}

omit [MeasurableSpace Ω] in
theorem field_reverse (S : Ω → Evolution d) :
    affineField (fun ω => reflectedEvolution (S ω)) = reversedField (affineField S) := by
  funext p t x ω
  exact reflected_affineDecrease _ _ _ _

theorem affine_equality (hd : 2 ≤ d) (h : AffineLaw μ (affineField S))
    (hH : Measurable H) (hdep : FiniteRangeDependence μ H)
    (hc : UniformCoercivity H)
    (hbar : ∀ p a, (∀ ω x, a ≤ H ω p x) → ∀ t > 0, ∀ ω,
      S ω t (plane p) 0 ≤ plane p 0 - t*a)
    (hb : ∀ p a, ∃ C M, ContactData μ S H p a C M)
    (hr : ∀ p a, ∃ C M, ContactData μ (fun ω => reflectedEvolution (S ω)) H p a C M) :
    ∀ n, ∀ hn : n ≠ 0, levelU μ hn (affineField S) = levelV μ hn (affineField S) := by
  let F := fun ω => reflectedEvolution (S ω)
  have hF : AffineLaw μ (affineField F) := by rw [field_reverse]; exact h.reversed
  have hFF : reversedField (affineField F) = affineField S := by
    rw [field_reverse]
    funext p t x ω
    simp [reversedField]
  have ht : ∀ n, ∀ hn : n ≠ 0, TangentConvergence μ (affineField S) hn :=
    fun _ hn => tangent_limit h hn hH hdep hb
  have hr' : ∀ n, ∀ hn : n ≠ 0, TangentConvergence μ (reversedField (affineField S)) hn := by
    rw [← field_reverse]
    exact fun _ hn => tangent_limit hF hn hH hdep hr
  have hstep : BoundaryStep μ (reversedField (affineField S)) := by
    rw [← field_reverse]
    apply boundary_step hd hF hdep hr
    rw [hFF]
    exact ht
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  exact threshold_induction h ht hr' (boundary_step hd h hdep hb hr') hstep
    (fun _ hn => level_coercivity hn h hc hbar)

structure AffineConclusion (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → Evolution d)
    (U : Space d → ℝ) : Prop where
  levels : ∀ n, ∀ hn : n ≠ 0, levelU μ hn (affineField S) = U ∧ levelV μ hn (affineField S) = U
  lipschitz : ∀ P ≥ (1:ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
    |U p - U q| ≤ M * dist p q
  coercive : ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p
  fixed : ∀ n : ℕ, n ≠ 0 → ∀ P J η A : ℝ, 0 ≤ J → 0 < η → 0 < A →
    ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real {ω | ∃ x p : Space d, ‖x‖ ≤ J*t ∧ ‖p‖ ≤ P ∧
      η < |affineDecrease (S ω) t x p - U p|} ≤ Real.exp (-A * Real.log t ^ n)
  later : ∀ n : ℕ, n ≠ 0 → ∀ P J ν η A : ℝ, 0 ≤ J → 0 ≤ ν → 0 < η → 0 < A →
    ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real {ω | ∃ u ≥ t, ∃ x p : Space d, ‖x‖ ≤ J*u^ν ∧ ‖p‖ ≤ P ∧
      η < |affineDecrease (S ω) u x p - U p|} ≤ Real.exp (-A * Real.log t ^ n)
  common : ∀ᵐ ω ∂μ, UniformAffineConvergence (S ω) U

theorem affine_conclusion (hd : 2 ≤ d) (h : AffineLaw μ (affineField S))
    (hH : Measurable H) (hdep : FiniteRangeDependence μ H)
    (hc : UniformCoercivity H)
    (hbar : ∀ p a, (∀ ω x, a ≤ H ω p x) → ∀ t > 0, ∀ ω,
      S ω t (plane p) 0 ≤ plane p 0 - t*a)
    (hb : ∀ p a, ∃ C M, ContactData μ S H p a C M)
    (hr : ∀ p a, ∃ C M, ContactData μ (fun ω => reflectedEvolution (S ω)) H p a C M) :
    AffineConclusion μ S (levelU μ one_ne_zero (affineField S)) := by
  have he := affine_equality hd h hH hdep hc hbar hb hr
  refine ⟨fun _ hn => same_effective h he hn,effective_lipschitz h,?_,
    fun _ hn _ _ _ _ hJ hη hA => affine_deviation h he hn hJ hη hA,?_,
    common_affine_event h rfl (he _ one_ne_zero).symm⟩
  · rw [he _ one_ne_zero]
    exact level_coercivity one_ne_zero h hc hbar
  intro n hn P J ν η A hJ hν hη hA
  obtain ⟨hu,hv⟩ := same_effective h he hn
  exact eventually_atTop.mp (h.abs_later (P := P) hn hu hv hJ hν hη A hA)

end FiniteRange.HJ
