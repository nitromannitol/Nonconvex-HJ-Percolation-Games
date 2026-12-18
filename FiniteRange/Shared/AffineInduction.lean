import FiniteRange.Shared.Reflection

/-! HJ G8/G9. Induction is over the tail exponent. Only the single
preceding equality is passed to the boundary argument, and only the original
lower threshold needs to escape. -/
open Filter MeasureTheory Topology
namespace FiniteRange.Shared
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω}
local notation "V" => EuclideanSpace ℝ (Fin d)

def BoundaryStep (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Observation d Ω) :=
  ∀ n : ℕ, (∀ hn : n ≠ 0, levelU μ hn X = levelV μ hn X) →
    Boundary (levelV μ (Nat.succ_ne_zero n) X) (levelU μ (Nat.succ_ne_zero n) X)

theorem threshold_induction [Nonempty (Fin d)] (h : AffineLaw μ X)
    (ht : ∀ n, ∀ hn : n ≠ 0, TangentConvergence μ X hn)
    (ht' : ∀ n, ∀ hn : n ≠ 0, TangentConvergence μ (reversedField X) hn)
    (hb : BoundaryStep μ X) (hb' : BoundaryStep μ (reversedField X))
    (growth : ∀ n, ∀ hn : n ≠ 0, ∀ a : ℝ, ∃ R : ℝ,
      ∀ p, R ≤ ‖p‖ → a ≤ levelV μ hn X p) :
    ∀ n, ∀ hn : n ≠ 0, levelU μ hn X = levelV μ hn X := by
  intro n
  induction n with
  | zero => intro hn; contradiction
  | succ n ih =>
    intro hn
    have hrev : ∀ h' : n ≠ 0, levelU μ h' (reversedField X) = levelV μ h' (reversedField X) := by
      intro h'
      obtain ⟨hu,hv⟩ := reversed_levels h h'
      rw [hu,hv,ih h']
    have hr := hb' n hrev
    obtain ⟨hu,hv⟩ := reversed_levels h hn
    rw [hv,hu] at hr
    obtain ⟨cu,cv,hle⟩ := h.levels hn
    exact coercive_equality (origin X) cv cu hle (active_lower h hn (ht' _ hn))
      (active_upper h hn (ht _ hn)) (hb n ih) hr (growth _ hn)

theorem same_effective (h : AffineLaw μ X)
    (he : ∀ n, ∀ hn : n ≠ 0, levelU μ hn X = levelV μ hn X) (hk : k ≠ 0) :
    levelU μ hk X = levelU μ one_ne_zero X ∧ levelV μ hk X = levelU μ one_ne_zero X := by
  have ht : Tendsto (fun t : ℝ => t) atTop atTop := tendsto_id
  rw [← he _ hk,and_self]
  funext p
  exact strong_unique μ ht hk one_ne_zero (h.bounded_origin (strong ht hk) p)
    (congrFun (he _ hk) p) (h.bounded_origin (strong ht one_ne_zero) p)
    (congrFun (he _ one_ne_zero) p)

theorem effective_lipschitz (h : AffineLaw μ X) (P : ℝ) (hP : 1 ≤ P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p q : V, ‖p‖ ≤ P → ‖q‖ ≤ P →
      |levelU μ one_ne_zero X p - levelU μ one_ne_zero X q| ≤ M * dist p q := by
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) one_ne_zero
  obtain ⟨M,hM,hm⟩ := h.slopes R P hP
  exact ⟨M,hM,fun p q hp hq => (slope_levels (h.bounded_origin R) hm p q hp hq).1⟩

theorem affine_deviation (h : AffineLaw μ X)
    (he : ∀ n, ∀ hn : n ≠ 0, levelU μ hn X = levelV μ hn X) (hk : k ≠ 0)
    {P J η A : ℝ} (hJ : 0 ≤ J) (hη : 0 < η) (hA : 0 < A) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, μ.real {ω | ∃ x p : V, ‖x‖ ≤ J*t ∧ ‖p‖ ≤ P ∧
      η < |X p t x ω - levelU μ one_ne_zero X p|} ≤ Real.exp (-A * Real.log t ^ k) := by
  obtain ⟨hu,hv⟩ := same_effective h he hk
  have hh := h.abs_later (P := P) hk hu hv hJ (zero_le_one : (0:ℝ) ≤ 1) hη
  apply eventually_atTop.mp
  filter_upwards [hh A hA] with t ht
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) ht
  rintro ω ⟨x,p,hx,hp,hbad⟩
  exact ⟨t,le_rfl,x,p,by rwa [Real.rpow_one],hp,hbad⟩

end
end FiniteRange.Shared
