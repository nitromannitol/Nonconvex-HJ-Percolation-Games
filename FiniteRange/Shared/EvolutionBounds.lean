import FiniteRange.Shared.AffineLaw

/-! Passage from the deterministic slope and time estimates to the probability
bounds for affine evolution. -/
open MeasureTheory Filter Set Topology
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d l : ℕ} {S : Ω → Evolution d}

noncomputable def affineField (S : Ω → Evolution d) : Observation d Ω :=
  fun p t x ω => affineDecrease (S ω) t x p

omit [IsProbabilityMeasure μ] in
theorem affineLaw_of_evolution
    (ha : ∀ ω, AddsConstants (S ω))
    (hstat : ∀ p t, 0 < t → ∀ x (s : Set ℝ), MeasurableSet s →
      μ ((fun ω => affineDecrease (S ω) t x p) ⁻¹' s) =
      μ ((fun ω => affineDecrease (S ω) t 0 p) ⁻¹' s))
    (h : ∀ P ≥ (1:ℝ), ∃ A L M : ℝ, 0 ≤ A ∧ 0 ≤ L ∧ 0 ≤ M ∧
      (∀ ω, LocalOrder (S ω) P M) ∧
      ∀ ω p, ‖p‖ ≤ P → ∀ t > 0, SpatialLipschitz L (S ω t (plane p)) ∧
        ∀ x, |plane p x - S ω t (plane p) x| ≤ A * t ∧
          ∀ u ≥ t, |S ω u (plane p) x - S ω t (plane p) x| ≤ A * (u - t)) :
    AffineLaw μ (affineField S) := by
  refine ⟨?_,hstat,?_⟩
  · intro p
    obtain ⟨A,_,_,_,_,_,_,hb⟩ := h (max 1 ‖p‖) (le_max_left _ _)
    refine ⟨A, fun t ht x ω => ?_⟩
    unfold affineField affineDecrease decrease
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact ((hb ω p (le_max_right _ _) t ht).2 x).1
  intro P hP
  obtain ⟨A,L,M,hA,hL,hM,hl,hb⟩ := h P hP
  refine ⟨P+L+2*A,M,by linarith,hM,?_,?_⟩
  · intro p hp t ht u hu x y ω
    obtain ⟨hsp,htm⟩ := hb ω p hp t ht
    obtain ⟨htr,hage⟩ := htm x
    have hi := affineDecrease_space_time_bound ht hu.1 hA hL p x y hp hsp (hage u hu.1) htr
    unfold affineField
    rw [dist_eq_norm]
    refine le_trans ?_ hi
    rw [add_comm]
    exact abs_sub_le _ (affineDecrease (S ω) t x p) _
  intro t ht x ω p q hp hq
  rw [dist_eq_norm]
  exact affineDecrease_slope_bound ht (ha ω) (hl ω) x p q hp hq

theorem level_range {X : Observation d Ω} (hl : l ≠ 0) (p : Space d) {a b : ℝ}
    (hr : ∀ t > 0, ∀ ω, a ≤ X p t 0 ω ∧ X p t 0 ω ≤ b) :
    a ≤ levelV μ hl X p ∧ levelV μ hl X p ≤ levelU μ hl X p ∧ levelU μ hl X p ≤ b :=
  strong_range μ (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id)
    hl (X := origin X p) ((eventually_gt_atTop 0).mono hr)

theorem level_coercivity {H : Ω → Hamiltonian d} (hl : l ≠ 0)
    (hbounded : AffineLaw μ (affineField S)) (hc : UniformCoercivity H)
    (hbar : ∀ p a, (∀ ω x, a ≤ H ω p x) → ∀ t > 0, ∀ ω,
      S ω t (plane p) 0 ≤ plane p 0 - t*a) :
    ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ levelV μ hl (affineField S) p := by
  intro a
  obtain ⟨R,_,hR⟩ := hc a
  refine ⟨R,fun p hp => ?_⟩
  let G := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  have hb : ∀ᶠ z in G.good μ, a ≤ origin (affineField S) p z := by
    apply G.of_eventually μ (P := fun t ω => a ≤ affineDecrease (S ω) t 0 p)
    filter_upwards [eventually_gt_atTop 0] with t ht ω
    unfold affineDecrease decrease
    rw [le_div_iff₀ ht]
    linarith [hbar p a (fun ω x => hR ω p x hp) t ht ω]
  exact (hbounded.bounded_origin G p).le_lower hb

theorem common_affine_event (h : AffineLaw μ (affineField S))
    {U : Space d → ℝ} (hu : levelU μ one_ne_zero (affineField S) = U)
    (hv : levelV μ one_ne_zero (affineField S) = U) :
    ∀ᵐ ω ∂μ, UniformAffineConvergence (S ω) U := by
  filter_upwards [h.full_event hu hv] with ω hω P J ε _ _ hε
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (hω P J ε hε)
  exact ⟨t₀, fun t ht' _ x p hx hp => (ht t ht' x p hx hp).le⟩

end FiniteRange.HJ
