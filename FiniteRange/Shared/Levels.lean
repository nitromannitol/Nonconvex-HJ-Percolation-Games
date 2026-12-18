import FiniteRange.Shared.UniformTail
import FiniteRange.Shared.Boundary

/-! Strict threshold calculus for locally equi-Lipschitz observations. -/
open Filter MeasureTheory Set Topology
namespace FiniteRange.Shared
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] {α : Type*} {F : Filter α}
    {X : E → α → ℝ}

def EquiSlopes (F : Filter α) (X : E → α → ℝ) : Prop :=
  ∀ P ≥ (1 : ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in F, ∀ p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
    |X p i - X q i| ≤ M * dist p q

theorem EquiSlopes.local_control (he : EquiSlopes F X) (p : E) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in F,
      ∀ q, dist q p < δ → dist (X p i) (X q i) < ε := by
  obtain ⟨M,hM,h⟩ := he (‖p‖+1) (by linarith [norm_nonneg p])
  have hpos : 0 < M+1 := by linarith
  refine ⟨min 1 (ε/(M+1)), lt_min one_pos (div_pos hε hpos), ?_⟩
  filter_upwards [h] with i hi q hq
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp hq
  have hq' : ‖q‖ ≤ ‖p‖+1 := by linarith [(abs_le.mp (abs_norm_sub_norm_le q p)).2, dist_eq_norm q p]
  rw [Real.dist_eq]
  refine (hi p q (by linarith) hq').trans_lt ?_
  rw [dist_comm]
  linarith [(lt_div_iff₀ hpos).mp hq₂, (show 0 ≤ dist q p from dist_nonneg)]

theorem continuous_of_slope_bounds {U : E → ℝ}
    (h : ∀ P ≥ (1 : ℝ), ∃ M : ℝ, 0 ≤ M ∧ ∀ p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
      |U p - U q| ≤ M * dist p q) : Continuous U := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  have h' : EquiSlopes (⊤ : Filter Unit) (fun p _ => U p) := by
    intro P hP
    obtain ⟨M,hM,hm⟩ := h P hP
    exact ⟨M,hM,Eventually.of_forall fun _ => hm⟩
  obtain ⟨δ,hδ,he⟩ := h'.local_control p ε hε
  obtain ⟨_,hi⟩ := he.exists
  exact ⟨δ,hδ,fun q hq => (dist_comm _ _).trans_lt (hi q hq)⟩

variable [F.NeBot]

theorem slope_levels (hb : ∀ p, TailBound F (X p)) {M P : ℝ}
    (hm : ∀ᶠ i in F, ∀ p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
      |X p i - X q i| ≤ M * dist p q) (p q : E) (hp : ‖p‖ ≤ P) (hq : ‖q‖ ≤ P) :
    |upper F (X p) - upper F (X q)| ≤ M * dist p q ∧
    |lower F (X p) - lower F (X q)| ≤ M * dist p q := by
  have h : ∀ᶠ i in F, X p i ≤ X q i + M * dist p q := hm.mono fun i hi => by
    linarith [(abs_le.mp (hi p q hp hq)).2]
  have h' : ∀ᶠ i in F, X q i ≤ X p i + M * dist p q := hm.mono fun i hi => by
    linarith [(abs_le.mp (hi p q hp hq)).1]
  constructor
  · have a := upper_transfer (hb p) (hb q) h
    have b := upper_transfer (hb q) (hb p) h'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have a := lower_transfer (hb p) (hb q) h
    have b := lower_transfer (hb q) (hb p) h'
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem continuous_levels (hb : ∀ p, TailBound F (X p)) (he : EquiSlopes F X) :
    Continuous (fun p => upper F (X p)) ∧ Continuous (fun p => lower F (X p)) := by
  constructor
  · apply continuous_of_slope_bounds
    intro P hP
    obtain ⟨M,hM,hm⟩ := he P hP
    exact ⟨M,hM,fun p q hp hq => (slope_levels hb hm p q hp hq).1⟩
  · apply continuous_of_slope_bounds
    intro P hP
    obtain ⟨M,hM,hm⟩ := he P hP
    exact ⟨M,hM,fun p q hp hq => (slope_levels hb hm p q hp hq).2⟩

variable [NormedSpace ℝ E] [ProperSpace E]

omit [F.NeBot] in
theorem active_convergence {U : E → ℝ} (he : EquiSlopes F X) (hu : Continuous U)
    (h : ∀ p, Tangent U p → Tendsto (X p) F (𝓝 (U p))) (p : E) (hp : Active U p) :
    Tendsto (X p) F (𝓝 (U p)) :=
  tendsto_on_closure (active_mem_closure hu hp) hu.continuousAt
    (he.local_control p) h

end
end FiniteRange.Shared
