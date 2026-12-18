import FiniteRange.HJ.TestBounds
import FiniteRange.HJ.Projection

noncomputable section

namespace FiniteRange.HJ
open scoped NNReal

open Filter Set
open scoped Topology

variable {d : ℕ}

def openCone (x : Space d) (T M : ℝ) : Set (SpaceTime d) :=
  {z | 0 < z.2 ∧ z.2 < T ∧ ‖z.1 - x‖ < M * (T - z.2)}

def closedCone (x : Space d) (T M : ℝ) : Set (SpaceTime d) :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ T ∧ ‖z.1 - x‖ ≤ M * (T - z.2)}

theorem isOpen_openCone (x : Space d) (T M : ℝ) : IsOpen (openCone x T M) := by
  unfold openCone
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (continuous_fst.sub continuous_const).norm
        (continuous_const.mul (continuous_const.sub continuous_snd))))

theorem openCone_subset_closedCone (x : Space d) (T M : ℝ) :
    openCone x T M ⊆ closedCone x T M :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- X3, Bardi--Capuzzo-Dolcetta III, Theorem 3.12, specialized to closed
backward cones in dimension d and the momentum and spatial moduli stated
in EXTERNAL.md. This is an explicit external theorem parameter. -/
def ConeComparisonX3 (d : ℕ) : Prop :=
  ∀ (H : Hamiltonian d) (x : Space d) (T M : ℝ), 0 < T → 0 < M →
    ContinuousOn (Function.uncurry H) (Set.univ ×ˢ Metric.closedBall x (M * T)) →
    (∀ y ∈ Metric.closedBall x (M * T), ∀ p q, |H p y - H q y| ≤ M * ‖p - q‖) →
    (∃ θ : Modulus, ∀ y ∈ Metric.closedBall x (M * T),
      ∀ z ∈ Metric.closedBall x (M * T), ∀ p,
        |H p y - H p z| ≤ θ ‖y - z‖ + θ (‖p‖ * ‖y - z‖)) →
    ∀ u w : SpaceTime d → ℝ,
      ContinuousOn u (closedCone x T M) → ContinuousOn w (closedCone x T M) →
      IsSubsolution H (openCone x T M) u → IsSupersolution H (openCone x T M) w →
      (∀ y ∈ Metric.closedBall x (M * T), u (y, 0) ≤ w (y, 0)) →
      ∀ z ∈ openCone x T M, u z ≤ w z

/-- Order throughout the open cone extends to its vertex by continuity
along the central vertical line. -/
theorem cone_vertex_order {x : Space d} {T M : ℝ} (hT : 0 < T) (hM : 0 < M)
    {u w : SpaceTime d → ℝ}
    (hu : ContinuousOn u (closedCone x T M))
    (hw : ContinuousOn w (closedCone x T M))
    (hord : ∀ z ∈ openCone x T M, u z ≤ w z) :
    u (x, T) ≤ w (x, T) := by
  have hvertex : (x, T) ∈ closedCone x T M := by
    simp [closedCone, hT.le]
  have hcentral : ∀ᶠ t in 𝓝[<] T, (x, t) ∈ openCone x T M := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT),
      self_mem_nhdsWithin] with t ht htT
    exact ⟨ht, htT, by simpa using mul_pos hM (sub_pos.mpr htT)⟩
  have ht : Tendsto (fun t : ℝ => (x, t)) (𝓝[<] T) (𝓝[closedCone x T M] (x, T)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨(continuous_const.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds,
      hcentral.mono fun t hh => openCone_subset_closedCone x T M hh⟩
  exact le_of_tendsto_of_tendsto ((hu (x, T) hvertex).tendsto.comp ht)
    ((hw (x, T) hvertex).tendsto.comp ht)
    (hcentral.mono fun t hh => hord (x, t) hh)

/-- Projecting momenta onto an enclosing ball preserves every upper test
of a spatially Lipschitz subsolution. -/
theorem projected_subsolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {L R : ℝ} (hD : IsOpen D)
    (hL : 0 ≤ L) (hLR : L ≤ R)
    (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x, z.2)))
    (hu : IsSubsolution H D u) :
    IsSubsolution (fun p x => H (radialProjection R p) x) D u := by
  refine ⟨hu.1, ?_⟩
  intro z hz φ hφ p r hderiv hm
  have hp := upper_test_spatial_norm hL (hLip z hz) hderiv (hm.isLocalMax (hD.mem_nhds hz))
  change r + H (radialProjection R p) z.1 ≤ 0
  rw [radialProjection_eq (hp.trans hLR)]
  exact hu.2 z hz φ hφ p r hderiv hm

/-- The corresponding projection of lower test slopes. -/
theorem projected_supersolution {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u : SpaceTime d → ℝ} {L R : ℝ} (hD : IsOpen D)
    (hL : 0 ≤ L) (hLR : L ≤ R)
    (hLip : ∀ z ∈ D, SpatialLipschitz L (fun x => u (x, z.2)))
    (hu : IsSupersolution H D u) :
    IsSupersolution (fun p x => H (radialProjection R p) x) D u := by
  refine ⟨hu.1, ?_⟩
  intro z hz φ hφ p r hderiv hm
  have hp := lower_test_spatial_norm hL (hLip z hz) hderiv (hm.isLocalMin (hD.mem_nhds hz))
  change 0 ≤ r + H (radialProjection R p) z.1
  rw [radialProjection_eq (hp.trans hLR)]
  exact hu.2 z hz φ hφ p r hderiv hm

/-- D3, cone comparison for solutions with global spatial slice bounds, by
projecting into the momentum ball and applying only the listed X3 theorem.
The upper and lower tests see unchanged Hamiltonian values. -/
theorem cone_comparison_of_projection (X3 : ConeComparisonX3 d)
    {H : Hamiltonian d} {x : Space d} {T M L R : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hL : 0 ≤ L) (hLR : L ≤ R)
    (hc : Continuous (Function.uncurry H))
    (hH : ∀ y p q, ‖p‖ ≤ R → ‖q‖ ≤ R → |H p y - H q y| ≤ M * ‖p - q‖)
    (θ : Modulus)
    (hmod : ∀ y z p, ‖p‖ ≤ R → |H p y - H p z| ≤ θ ‖y - z‖)
    {u w : SpaceTime d → ℝ}
    (hu : ContinuousOn u (closedCone x T M))
    (hw : ContinuousOn w (closedCone x T M))
    (hsub : IsSubsolution H (openCone x T M) u)
    (hsup : IsSupersolution H (openCone x T M) w)
    (husp : ∀ z ∈ openCone x T M, SpatialLipschitz L (fun y => u (y, z.2)))
    (hwsp : ∀ z ∈ openCone x T M, SpatialLipschitz L (fun y => w (y, z.2)))
    (hbase : ∀ y ∈ Metric.closedBall x (M * T), u (y, 0) ≤ w (y, 0)) :
    u (x, T) ≤ w (x, T) := by
  have hR := hL.trans hLR
  let K : Hamiltonian d := fun p x => H (radialProjection R p) x
  have hproj : LipschitzWith 1 (radialProjection (d := d) R) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using radialProjection_nonexpansive hR p q
  have hcK : Continuous (Function.uncurry K) := hc.comp
    ((hproj.continuous.comp continuous_fst).prodMk continuous_snd)
  have hlipK : ∀ y p q, |K p y - K q y| ≤ M * ‖p - q‖ := by
    intro y p q
    exact (hH y _ _ (radialProjection_norm_le hR p) (radialProjection_norm_le hR q)).trans
      (mul_le_mul_of_nonneg_left (radialProjection_nonexpansive hR p q) hM.le)
  have hmodK : ∀ y z p, |K p y - K p z| ≤ θ ‖y - z‖ + θ (‖p‖ * ‖y - z‖) := by
    intro y z p
    exact (hmod y z _ (radialProjection_norm_le hR p)).trans
      (le_add_of_nonneg_right (θ.nonneg _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
  have hord := X3 K x T M hT hM hcK.continuousOn
    (fun y _ p q => hlipK y p q) ⟨θ, fun y _ z _ p => hmodK y z p⟩
    u w hu hw (projected_subsolution (isOpen_openCone x T M) hL hLR husp hsub)
    (projected_supersolution (isOpen_openCone x T M) hL hLR hwsp hsup) hbase
  exact cone_vertex_order hT hM hu hw hord

end FiniteRange.HJ
