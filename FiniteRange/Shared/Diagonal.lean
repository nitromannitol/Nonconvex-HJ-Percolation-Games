import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-! Games C5. One subsequence inside a prescribed sequence for all starts,
rules and evaluations. Independence is used between scales of a single fixed
test. No independence between starts, rules, or endpoint events is needed. -/
open ProbabilityTheory MeasureTheory Filter Topology
open scoped ENNReal

namespace FiniteRange.Shared
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem recurrent_tests {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n))
    (hi : iIndepSet E μ) {p : ℝ≥0∞} (hp : p ≠ 0) (he : ∀ n, p ≤ μ (E n)) :
    ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, ω ∈ E n := by
  have hsum : (∑' n, μ (E n)) = ∞ := by
    refine top_unique ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hp]
    exact ENNReal.tsum_le_tsum he
  have hmeas : MeasurableSet (limsup E atTop) := by
    rw [limsup_eq_iInf_iSup_of_nat']
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => hm (i+n)
  have h := (mem_ae_iff_prob_eq_one hmeas).mpr (measure_limsup_eq_one hm hi hsum)
  exact (show ∀ᵐ ω ∂μ, ω ∈ limsup E atTop from h).mono fun _ hω =>
    mem_limsup_iff_frequently_mem.mp hω

theorem diagonal_indices {P : ℕ → ℕ → Prop}
    (h : ∀ k, ∃ᶠ n in atTop, P k n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k (φ k) := by
  choose next h1 h2 using fun k m => frequently_atTop'.mp (h k) m
  let φ := Nat.rec (motive := fun _ => ℕ) (next 0 0) (fun k n => next (k+1) n)
  refine ⟨φ,strictMono_nat_of_lt_succ (fun k => h1 (k+1) (φ k)),?_⟩
  rintro (_ | k)
  · exact h2 0 0
  · exact h2 (k+1) (φ k)

/-- The index type I can include a start, an announcement rule and a Boolean
selecting one of the two evaluations. Use a common box size for each start. -/
theorem diagonal_limit {X : ℕ → I → ℝ} {a : ℝ} (size : I → ℕ)
    {error : ℕ → ℝ} (he : Tendsto error atTop (𝓝 0))
    (hf : ∀ k, ∃ᶠ n in atTop, ∀ i, size i ≤ k → |X n i - a| ≤ error k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Tendsto (fun k => X (φ k) i) atTop (𝓝 a) := by
  obtain ⟨φ,hφ,h⟩ := diagonal_indices hf
  refine ⟨φ,hφ,?_⟩
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε),eventually_ge_atTop (size i)] with k hk hki
  rw [Real.dist_eq]
  exact (h k i hki).trans_lt hk

theorem simultaneous_endpoint {X : Ω → ℕ → I → ℝ} {a : ℝ} (size : I → ℕ)
    {error : ℕ → ℝ} (he : Tendsto error atTop (𝓝 0))
    (E : ℕ → ℕ → Set Ω) (n : ℕ → ℕ → ℕ)
    (hn : ∀ k, Tendsto (n k) atTop atTop)
    (hm : ∀ k j, MeasurableSet (E k j)) (hi : ∀ k, iIndepSet (E k) μ)
    (hp : ∀ k, ∃ p : ℝ≥0∞, p ≠ 0 ∧ ∀ j, p ≤ μ (E k j))
    (hb : ∀ k j ω, ω ∈ E k j → ∀ i, size i ≤ k → |X ω (n k j) i - a| ≤ error k) :
    ∀ᵐ ω ∂μ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun k => X ω (φ k) i) atTop (𝓝 a) := by
  have h : ∀ᵐ ω ∂μ, ∀ k, ∃ᶠ j in atTop, ω ∈ E k j := by
    refine ae_all_iff.mpr fun k => ?_
    obtain ⟨p,hp',hE⟩ := hp k
    exact recurrent_tests (hm k) (hi k) hp' hE
  filter_upwards [h] with ω hω
  refine diagonal_limit size he (fun k => frequently_atTop.mpr ?_)
  intro N
  obtain ⟨j,hj,hj'⟩ := ((hω k).and_eventually
    ((hn k).eventually (eventually_ge_atTop N))).exists
  exact ⟨n k j, hj', hb k j ω hj⟩

end FiniteRange.Shared
