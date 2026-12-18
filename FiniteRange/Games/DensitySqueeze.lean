import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! G3: a common-event lemma for monotone densities. A convergence
parameter can include the horizon, discount rate, starting point and
its proportional box by choosing the corresponding nontrivial filter. -/

open MeasureTheory Filter Topology Set

namespace FiniteRange.Games

noncomputable section

variable {Ω B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Pointwise monotone random evaluations with deterministic limits have
nondecreasing limits and one common event for every real density. The
argument uses rational densities and the countable discontinuities of
the limit function, including jumps at the endpoints of [0,1]. -/
theorem density_common_event (l : Filter B) [NeBot l]
    (F : Ω → ℝ → B → ℝ) (v : ℝ → ℝ)
    (hmono : ∀ ω b, Monotone (fun θ => F ω θ b))
    (hconv : ∀ θ, ∀ᵐ ω ∂μ, Tendsto (F ω θ) l (𝓝 (v θ))) :
    Monotone v ∧ ∀ᵐ ω ∂μ, ∀ θ, Tendsto (F ω θ) l (𝓝 (v θ)) := by
  have hm : Monotone v := by
    intro a b hab
    obtain ⟨ω,ha,hb⟩ := ((hconv a).and (hconv b)).exists
    exact le_of_tendsto_of_tendsto' ha hb (fun x => hmono ω x hab)
  refine ⟨hm,?_⟩
  let J := {θ : ℝ | ¬ContinuousAt v θ}
  have hJ : J.Countable := hm.countable_not_continuousAt
  letI : Countable ↥J := hJ.to_subtype
  have hq : ∀ᵐ ω ∂μ, ∀ q : ℚ, Tendsto (F ω (q:ℝ)) l (𝓝 (v (q:ℝ))) :=
    ae_all_iff.mpr fun q => hconv q
  have hd : ∀ᵐ ω ∂μ, ∀ θ : J, Tendsto (F ω θ) l (𝓝 (v θ)) :=
    ae_all_iff.mpr fun θ => hconv θ
  filter_upwards [hq,hd] with ω hq hd θ
  by_cases hc : ContinuousAt v θ
  · rw [Metric.tendsto_nhds] at *
    intro ε hε
    obtain ⟨δ,hδ,hvδ⟩ := Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
    obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn (show θ-δ<θ by linarith)
    obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn (show θ<θ+δ by linarith)
    have ha : dist (v a) (v θ)<ε/2 := hvδ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have hb : dist (v b) (v θ)<ε/2 := hvδ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    filter_upwards [Metric.tendsto_nhds.mp (hq a) (ε/2) (by positivity),
      Metric.tendsto_nhds.mp (hq b) (ε/2) (by positivity)] with z hza hzb
    have hlow := hmono ω z ha₂.le
    have hhigh := hmono ω z hb₁.le
    rw [Real.dist_eq] at ha hb hza hzb ⊢
    exact abs_lt.mpr ⟨by linarith [(abs_lt.mp ha).1,(abs_lt.mp hza).1],
      by linarith [(abs_lt.mp hb).2,(abs_lt.mp hzb).2]⟩
  · exact hd ⟨θ,hc⟩

end
end FiniteRange.Games
