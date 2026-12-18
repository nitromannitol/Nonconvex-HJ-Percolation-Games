import FiniteRange.Games.DensitySqueeze
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact

/-! G3/G4: the monotone-density event on a countable dense set of slopes
extends to all slopes and uniform convergence on each compact slope set
by the common deterministic Lipschitz estimate. -/

open MeasureTheory Filter Topology Set TopologicalSpace

namespace FiniteRange.Games

noncomputable section

variable {Ω B P : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [MetricSpace P] [SeparableSpace P]

theorem density_tilt_common_event (l : Filter B) [NeBot l]
    (F : Ω → ℝ → P → B → ℝ) (v : ℝ → P → ℝ) {D : ℝ} (hD : 0≤D)
    (hm : ∀ ω p b, Monotone (fun θ => F ω θ p b))
    (hLip : ∀ ω θ, ∀ᶠ b in l, ∀ p q, |F ω θ p b-F ω θ q b|≤D*dist p q)
    (hc : ∀ θ p, ∀ᵐ ω ∂μ, Tendsto (F ω θ p) l (𝓝 (v θ p))) :
    (∀ p, Monotone (fun θ => v θ p)) ∧
    (∀ θ p q, |v θ p-v θ q|≤D*dist p q) ∧
    ∀ᵐ ω ∂μ, ∀ θ (K : Set P), IsCompact K → ∀ ε>0,
      ∀ᶠ b in l, ∀ p∈K, |F ω θ p b-v θ p|<ε := by
  classical
  have hm' (p : P) := (density_common_event l (fun ω θ => F ω θ p)
    (fun θ => v θ p) (fun ω b => hm ω p b) (fun θ => hc θ p)).1
  have hLip' (θ : ℝ) (p q : P) : |v θ p-v θ q|≤D*dist p q := by
    obtain ⟨ω,hp,hq⟩ := ((hc θ p).and (hc θ q)).exists
    exact le_of_tendsto (hp.sub hq).abs ((hLip ω θ).mono fun b hb => hb p q)
  refine ⟨hm',hLip',?_⟩
  obtain ⟨S,hS,hDense⟩ := exists_countable_dense P
  letI : Countable ↥S := hS.to_subtype
  have hDenseEvent : ∀ᵐ ω ∂μ, ∀ p : ↥S, ∀ θ, Tendsto (F ω θ p) l (𝓝 (v θ p)) :=
    ae_all_iff.mpr fun p => (density_common_event l (fun ω θ => F ω θ p)
      (fun θ => v θ p) (fun ω b => hm ω p b) (fun θ => hc θ p)).2
  filter_upwards [hDenseEvent] with ω hω θ K hK ε hε
  let δ := ε/(4*(D+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hcover : K ⊆ ⋃ p : ↥S, Metric.ball (p:P) δ := by
    intro x _
    obtain ⟨p,hp,hpx⟩ := Metric.mem_closure_iff.mp (hDense x) δ hδ
    exact Set.mem_iUnion.mpr ⟨⟨p,hp⟩, by simpa [Metric.mem_ball,dist_comm] using hpx⟩
  obtain ⟨N,hN⟩ := hK.elim_finite_subcover (fun p : ↥S => Metric.ball (p:P) δ)
    (fun p => Metric.isOpen_ball) hcover
  have hnear : ∀ᶠ b in l, ∀ (p : ↥S), p∈N → |F ω θ p b-v θ p|<ε/2 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hω p θ) (ε/2) (by positivity)
  filter_upwards [hnear,hLip ω θ] with b hb hb' p hp
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp (hN hp)
  obtain ⟨hqN,hpq⟩ := Set.mem_iUnion.mp hq
  have h₁ := hb' p q
  have h₂ := hLip' θ q p
  rw [dist_comm (q:P) p] at h₂
  have hδ' : D*dist p q≤ε/4 := by
    have hh := mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hpq).le hD
    apply hh.trans
    dsimp [δ]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    have hde : D*(ε/(4*(D+1)))≤(D+1)*(ε/(4*(D+1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have he : (D+1)*(ε/(4*(D+1)))=ε/4 := by field_simp
    rw [he] at hde
    linarith
  rw [show F ω θ p b-v θ p=(F ω θ p b-F ω θ q b)+
      ((F ω θ q b-v θ q)+(v θ q-v θ p)) by ring]
  exact (abs_add_le _ _).trans_lt (by
    have h := abs_add_le (F ω θ q b-v θ q) (v θ q-v θ p)
    linarith [hb q hqN])

end
end FiniteRange.Games
