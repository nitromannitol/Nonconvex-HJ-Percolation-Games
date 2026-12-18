import FiniteRange.Shared.Selection
import FiniteRange.Games.Assembly.LowRings

/-! H9. On a common environment there is a high observation, together
with arbitrarily late low values at the origin, and any prescribed
finite family of tests whose total exceptional probability is small. -/
open Filter MeasureTheory Set Topology
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (pos : X →+ E)

def LateLow (p : E) (u : ℝ) (ω : Ω) : Prop :=
  ∃ᶠ t : ℕ in atTop, m.mean (projectedPotential pos p) t 0 ω < u

theorem late_low (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    (hd : Dense {q | m.reverse.LowBall (projectedPotential pos q)})
    {r : TailKind} {p : E} (ha : Active (m.floorLevel pos r) p)
    {u : ℝ} (hu : m.floorLevel pos r p < u) : ∀ᵐ ω ∂μ, m.LateLow pos p u ω := by
  have ht : Tendsto (m.point (projectedPotential pos p))
      ((vanishing (atTop : Filter ℕ)).good μ) (𝓝 (m.floorLevel pos r p)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [m.active_floor pos hdist hM h hd ha he] with z hz
    rw [Real.dist_eq]
    exact hz 0 (by simp)
  have hf : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ t : ℕ, n ≤ t ∧ m.mean (projectedPotential pos p) t 0 ω < u :=
    ae_all_iff.mpr fun n => ae_future_low ht hu (eventually_ge_atTop n)
  exact hf.mono fun _ hω => frequently_atTop.mpr hω

omit [FiniteDimensional ℝ E] in
theorem high_observation {r : TailKind} {p : E} {M e : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) (he : e < m.level pos r p)
    {P : ℕ → Ω → Prop} (hp : ∀ᶠ z in r.horizons.good μ, P z.1 z.2) :
    ∃ᶠ N : ℕ in atTop, ∃ ω, P N ω ∧
      ∃ x, dist x 0 ≤ N ∧ e < m.mean (projectedPotential pos p) N x ω := by
  have hh := high_environment (m.peak_tail (projectedPotential pos p) zero_le_one h r.horizons)
    he (P:=P) hp
  apply hh.mono
  rintro N ⟨ω,hω,hp⟩
  obtain ⟨x,hx,heq,_⟩ := m.peak_spec (projectedPotential pos p) zero_le_one (N,ω)
  exact ⟨ω,hp,x,by simpa only [one_mul] using hx,hω.trans_eq heq⟩

end
end FiniteRange.Games.TranslateModel
