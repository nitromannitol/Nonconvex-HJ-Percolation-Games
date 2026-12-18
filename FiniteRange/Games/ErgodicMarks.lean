import FiniteRange.Games.ErgodicAverages
import FiniteRange.Games.MarkDensity

/-! O2: along both directions of a stationary invertible generator,
the centered density of a decreasing family of marks tends to zero
after choosing a sufficiently late mark threshold at each sample. -/

open MeasureTheory Filter Topology
open scoped Classical

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def markIndicator (m : ℕ → Ω → Prop) (N : ℕ) (ω : Ω) : ℝ :=
  if m N ω then 1 else 0

theorem markIndicator_integrable (m : ℕ → Ω → Prop) (hm : ∀ N, MeasurableSet {ω | m N ω})
    (N : ℕ) : Integrable (markIndicator m N) μ := by
  apply Integrable.of_mem_Icc 0 1 (measurable_const.ite (hm N) measurable_const).aemeasurable
  exact Eventually.of_forall fun ω => by split <;> norm_num

theorem eventually_small_two_sided_marks (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hX6 : X6Pointwise μ) (m : ℕ → Ω → Prop)
    (hm : ∀ N, MeasurableSet {ω | m N ω}) (hanti : ∀ N K, N≤K → ∀ ω, m K ω → m N ω)
    (hlim : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ¬m N ω) :
    ∀ᵐ ω ∂μ, ∀ ε>0, ∃ N : ℕ, ∀ᶠ r : ℕ in atTop,
      (∑ j∈Finset.range r, markIndicator m N (T^[j] ω))+
        (∑ j∈Finset.range r, markIndicator m N (T.symm^[j] ω))≤ε*r := by
  have hi (N : ℕ) := markIndicator_integrable (μ := μ) m hm N
  let F := markIndicator m
  have hcond := conditional_marks_vanish (MeasurableSpace.invariants (T:Ω→Ω))
    (MeasurableSpace.invariants_le _) F (fun _ => (1:ℝ)) (integrable_const 1) hi
    (Eventually.of_forall fun ω N => by dsimp [F,markIndicator]; split <;> norm_num)
    (Eventually.of_forall fun ω N => by dsimp [F,markIndicator]; split <;> norm_num)
    (Eventually.of_forall fun ω N K h => by
      by_cases hk : m K ω
      · simp [F,markIndicator,hk,hanti N K h ω hk]
      · simp [F,markIndicator,hk]; split <;> norm_num)
    (hlim.mono fun ω hw => tendsto_const_nhds.congr' (hw.mono fun N h => by simp [F,markIndicator,h]))
  have hpos := ae_all_iff.mpr fun N => hX6 T hT (F N) (hi N)
  have hneg := ae_all_iff.mpr fun N => hX6 T.symm (hT.symm T) (F N) (hi N)
  have he : MeasurableSpace.invariants (T.symm:Ω→Ω)=MeasurableSpace.invariants (T:Ω→Ω) :=
    invariants_inverse T.toEquiv
  rw [he] at hneg
  filter_upwards [hcond,hpos,hneg] with ω hc hp hn ε hε
  obtain ⟨N,hN⟩ := ((tendsto_order.mp hc).2 (ε/4) (by positivity)).exists
  refine ⟨N,?_⟩
  have hP := (tendsto_order.mp (hp N)).2 (ε/2) (by linarith)
  have hN' := (tendsto_order.mp (hn N)).2 (ε/2) (by linarith)
  filter_upwards [hP,hN',eventually_gt_atTop 0] with r hr₁ hr₂ hr
  have hr' : (0:ℝ)<r := by exact_mod_cast hr
  change (∑ j∈Finset.range r, F N (T^[j] ω))/r<ε/2 at hr₁
  change (∑ j∈Finset.range r, F N (T.symm^[j] ω))/r<ε/2 at hr₂
  have hh₁ := (div_lt_iff₀ hr').mp hr₁
  have hh₂ := (div_lt_iff₀ hr').mp hr₂
  change (∑ j∈Finset.range r, F N (T^[j] ω))+
    (∑ j∈Finset.range r, F N (T.symm^[j] ω))≤ε*r
  linarith

end
end FiniteRange.Games
