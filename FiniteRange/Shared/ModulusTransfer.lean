import FiniteRange.Shared.Homogenization
import FiniteRange.Shared.ModulusVersion
import FiniteRange.HJ.GlobalPerturbation

/-! G10. Approximation of the affine observations at all positive times
and deterministic identification of the limit on one common event. -/
open MeasureTheory Filter Topology Set
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {d : ℕ} {Ω : Type*} {S : Ω → Evolution d} {H : Ω → Hamiltonian d}
    {G : ℕ → Ω → Hamiltonian d} {F : ℕ → Ω → Evolution d}
    {U : Space d → ℝ} {V : ℕ → Space d → ℝ}

def CloseHamiltonians (H : Ω → Hamiltonian d) (G : ℕ → Ω → Hamiltonian d) :=
  ∀ P ≥ (0:ℝ), ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ j ω p x, ‖p‖ ≤ P → |H ω p x-G j ω p x| ≤ e j

def ClosePlanes (S : Ω → Evolution d) (F : ℕ → Ω → Evolution d) :=
  ∀ P ≥ (0:ℝ), ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ j ω t, 0 < t → ∀ x p, ‖p‖ ≤ P →
      |affineDecrease (F j ω) t x p-affineDecrease (S ω) t x p| ≤ e j

theorem close_planes (h : CloseHamiltonians H G) (hs : CauchyFamily H S)
    (hf : ∀ j, CauchyFamily (G j) (F j)) (hm : ∀ j, UniformMomentumModulus (G j)) :
    ClosePlanes S F := by
  intro P hP
  obtain ⟨L,_,hL,_,hsp,_⟩ := hs.bound P hP
  obtain ⟨e,he,hlim,hb⟩ := h L hL
  refine ⟨e,he,hlim,?_⟩
  intro j ω t ht x p hp
  obtain ⟨hx,hp'⟩ := uniform_modulus_comparison (hm j) ω hL
  have huc := spatialLipschitz_uniformContinuous hP (plane_lipschitz hp)
  have hh := cauchy_hamiltonian_perturbation hL (he j) hx hp'
    (hs.solves ω _ huc) ((hf j).solves ω _ huc) (hsp ω _ (plane_lipschitz hp)) (hb j ω)
    x t ht.le
  unfold affineDecrease decrease
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,sub_sub_sub_cancel_left]
  exact hh

theorem uniform_limit_continuous (hv : ∀ j, Continuous (V j))
    (hl : ∀ P ≥ (0:ℝ), TendstoUniformlyOn V U atTop {p | ‖p‖ ≤ P}) : Continuous U := by
  rw [continuous_iff_continuousAt]
  intro p
  have hm := (hl (‖p‖+1) (by positivity)).continuousOn
    (Frequently.of_forall fun j => (hv j).continuousOn)
  exact hm.continuousAt (mem_of_superset
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (by linarith : ‖p‖ < ‖p‖+1)))
    (fun y h => show ‖y‖ ≤ ‖p‖+1 from le_of_lt h))

theorem effective_coercivity (hc : UniformCoercivity H) (hm : UniformMomentumModulus H)
    (hs : CauchyFamily H S) {ω : Ω} (h : UniformAffineConvergence (S ω) U) :
    ∀ a : ℝ, ∃ R : ℝ, ∀ p, R ≤ ‖p‖ → a ≤ U p := by
  intro a
  obtain ⟨R,_,hr⟩ := hc (a+1)
  refine ⟨R,?_⟩
  intro p hp
  obtain ⟨t₀,ht⟩ := h ‖p‖ 0 1 (norm_nonneg _) le_rfl one_pos
  let t := max 1 t₀
  have ht' : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  have hb := plane_upper hm hs.solves p (a+1) (fun ω x => hr ω p x hp) t ht' ω 0
  have hl : a+1 ≤ affineDecrease (S ω) t 0 p := by
    rw [affineDecrease,decrease,le_div_iff₀ ht']
    linarith
  linarith [(abs_le.mp (ht t (le_max_right _ _) ht' 0 p (by simp) le_rfl)).2]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem common_limit (h : ClosePlanes S F) (hf : ∀ j, AffineConclusion μ (F j) (V j)) :
    ∃ U, (∀ P ≥ (0:ℝ), TendstoUniformlyOn V U atTop {p | ‖p‖ ≤ P}) ∧
      ∀ᵐ ω ∂μ, UniformAffineConvergence (S ω) U := by
  have he : ∀ᵐ ω ∂μ, ∃ U, UniformAffineConvergence (S ω) U ∧
      ∀ P ≥ (0:ℝ), TendstoUniformlyOn V U atTop {p | ‖p‖ ≤ P} := by
    filter_upwards [ae_all_iff.mpr (fun j => (hf j).common)] with ω hω
    apply affine_approximation_transfer (Sj := fun j => F j ω) hω
    intro P hP
    obtain ⟨e,he,hlim,hb⟩ := h P hP
    exact ⟨e,he,hlim,fun j => hb j ω⟩
  obtain ⟨_,U,_,hU⟩ := he.exists
  refine ⟨U,hU,?_⟩
  filter_upwards [he] with ω hω
  obtain ⟨W,hw,hW⟩ := hω
  have hh : W = U := by
    funext p
    exact tendsto_nhds_unique ((hW _ (norm_nonneg p)).tendsto_at (x := p) (show ‖p‖ ≤ ‖p‖ from le_rfl))
      ((hU _ (norm_nonneg p)).tendsto_at (x := p) (show ‖p‖ ≤ ‖p‖ from le_rfl))
  exact hh ▸ hw

end FiniteRange.HJ
