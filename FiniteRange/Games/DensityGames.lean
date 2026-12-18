import FiniteRange.Games.DensityTilts
import FiniteRange.Games.MonotoneDensity
import FiniteRange.Games.DiagonalEdgeLaw

/-! G3/G4: the abstract monotone-density compact-tilt result applies to
the actual normalized finite games and discounted values. The site and
undirected-edge couplings satisfy its monotonicity and boundedness. -/

open MeasureTheory Filter Topology Set

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem game_density_horizon_compact (q : I → J → Site d) (g : ℝ → Ω → PayoffField (Site d) I J)
    (hm : ∀ ω x i j, Monotone (fun θ => g θ ω x i j)) (rule : Rule)
    (l : Filter (ℕ×Site d)) [NeBot l] (hl : ∀ᶠ nx in l, 0<nx.1)
    {D : ℝ} (hD : 0≤D) (hmove : ∀ i j, ‖embed (q i j)‖≤D)
    (v : ℝ → Space d → ℝ)
    (hconv : ∀ θ p, ∀ᵐ ω ∂μ,
      Tendsto (fun nx => (sampleGame q (g θ) ω p).average rule nx.1 nx.2) l (𝓝 (v θ p))) :
    (∀ p, Monotone (fun θ => v θ p)) ∧
      (∀ θ p r, |v θ p-v θ r|≤D*dist p r)∧
      ∀ᵐ ω ∂μ, ∀ θ (K : Set (Space d)), IsCompact K → ∀ ε>0,
        ∀ᶠ nx in l, ∀ p∈K, |(sampleGame q (g θ) ω p).average rule nx.1 nx.2-v θ p|<ε := by
  apply density_tilt_common_event l (fun ω θ p nx => (sampleGame q (g θ) ω p).average rule nx.1 nx.2) v hD _ _ hconv
  · intro ω p nx θ θ' h
    apply Game.average_reward_mono (sampleGame q (g θ) ω p) (sampleGame q (g θ') ω p) rule (fun _ _ _ => rfl)
    intro x i j
    exact sub_le_sub_right (hm ω x i j h) _
  · intro ω θ
    filter_upwards [hl] with nx hn p r
    rw [dist_eq_norm]
    exact average_tilt_lipschitz q (g θ) ω p r hmove rule hn nx.2

theorem game_density_discount_compact (q : I → J → Site d) (g : ℝ → Ω → PayoffField (Site d) I J)
    (hm : ∀ ω x i j, Monotone (fun θ => g θ ω x i j)) {M : ℝ} (hM : 0≤M)
    (hpay : ∀ θ ω x i j, |g θ ω x i j|≤M)
    (rule : Rule) (l : Filter (↥(Ioc (0:ℝ) 1)×Site d)) [NeBot l]
    {D : ℝ} (hD : 0≤D) (hmove : ∀ i j, ‖embed (q i j)‖≤D)
    (v : ℝ → Space d → ℝ)
    (hconv : ∀ θ p, ∀ᵐ ω ∂μ,
      Tendsto (fun rx => (sampleGame q (g θ) ω p).discountValue rule rx.1.val rx.2) l (𝓝 (v θ p))) :
    (∀ p, Monotone (fun θ => v θ p)) ∧
      (∀ θ p r, |v θ p-v θ r|≤D*dist p r)∧
      ∀ᵐ ω ∂μ, ∀ θ (K : Set (Space d)), IsCompact K → ∀ ε>0,
        ∀ᶠ rx in l, ∀ p∈K, |(sampleGame q (g θ) ω p).discountValue rule rx.1.val rx.2-v θ p|<ε := by
  apply density_tilt_common_event l (fun ω θ p rx => (sampleGame q (g θ) ω p).discountValue rule rx.1.val rx.2) v hD _ _ hconv
  · intro ω p rx θ θ' h
    apply Game.discount_reward_mono (sampleGame q (g θ) ω p) (sampleGame q (g θ') ω p) rule rx.1.property.1 rx.1.property.2
      (add_nonneg hM (mul_nonneg hD (norm_nonneg p)))
      (sampleGame_bound q (g θ) ω p (hpay θ ω) hmove)
      (sampleGame_bound q (g θ') ω p (hpay θ' ω) hmove) (fun _ _ _ => rfl)
    intro x i j
    exact sub_le_sub_right (hm ω x i j h) _
  · intro ω θ
    exact Eventually.of_forall fun rx p r => by
      rw [dist_eq_norm]
      exact discount_tilt_lipschitz q (g θ) ω p r hM hD (hpay θ ω) hmove rule
        rx.1.property.1 rx.1.property.2 rx.2

theorem densityField_bounded (θ : ℝ) (ω : Site 2→ℝ) (x : Site 2) (i j : Bool) :
    |densityField θ ω x i j|≤1 := by
  simp only [densityField,densityPayment]
  split <;> norm_num

theorem edgeDensityField_bounded (θ : ℝ) (ω : EdgeLabels) (x : Site 2) (i j : Bool) :
    |edgeDensityField θ ω x i j|≤1 := by
  simp only [edgeDensityField]
  split <;> norm_num

theorem edgeDensityField_mono (ω : EdgeLabels) (x : Site 2) (i j : Bool) :
    Monotone (fun θ => edgeDensityField θ ω x i j) := by
  intro θ θ' h
  change (if ω (diagonalEdgeIndex x i j)≤θ then (1:ℝ) else 0)≤
    if ω (diagonalEdgeIndex x i j)≤θ' then 1 else 0
  by_cases hx : ω (diagonalEdgeIndex x i j)≤θ
  · rw [if_pos hx,if_pos (hx.trans h)]
  · rw [if_neg hx]; split <;> norm_num

theorem edge_axes_independent : LinearIndependent ℝ
    (fun i : Fin 2 => if i=0 then embed horizontalStep else embed verticalStep) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun x : Space 2 => x 0) hg
  have h1 := congrArg (fun x : Space 2 => x 1) hg
  fin_cases i
  · simpa [Fin.sum_univ_two,verticalStep,horizontalStep,embed] using h0
  · simpa [Fin.sum_univ_two,verticalStep,horizontalStep,embed] using h1

end
end FiniteRange.Games
