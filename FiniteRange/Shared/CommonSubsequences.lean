import FiniteRange.Shared.GameEndpoint

/-! C5. The event may depend on the prescribed sequence. The two subsequences
on that event work for both evaluations at every start under all three rules. -/
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace FiniteRange.Games.Counterexample
open FiniteRange.Shared

variable {Z I J : Type*} [AddCommGroup Z] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def CommonLimit (G : Game Z I J) (ν : ℕ → ℕ) (a : ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x rule,
    Tendsto (fun j => G.average rule (ν (φ j)) x) atTop (𝓝 a) ∧
    Tendsto (fun j => G.discountValue rule (1 / (ν (φ j) : ℝ)) x) atTop (𝓝 a)

theorem commonLimit_pad {d : ℕ} {ω : BondField (Site (d+2))} {ν : ℕ → ℕ} {a : ℝ}
    (h : CommonLimit (game (planeJump d) ω) ν a) : CommonLimit (extendedGame d ω) ν a := by
  obtain ⟨φ,hφ,h⟩ := h
  refine ⟨φ,hφ,fun x rule => ?_⟩
  constructor
  · simp only [Game.average,Game.total,extendedGame_evaluation d ω rule zero_le_one]
    exact (h x rule).1
  · have he (j : ℕ) := extendedGame_discount d ω rule
      (show 0 ≤ 1 / (ν (φ j) : ℝ) by positivity) x
    simp_rw [he]
    exact (h x rule).2

noncomputable def errorRate (k : ℕ) := 4 / ((k+3 : ℕ):ℝ)

theorem errorRate_zero : Tendsto errorRate atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (show Tendsto (fun k : ℕ => k+3) atTop atTop from tendsto_atTop_mono (fun k => Nat.le_add_right k 3) tendsto_id))

omit [AddCommGroup Z] in
theorem common_from_tests (p : unitInterval) (G : BondField Z → Game Z I J)
    (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) (size : Z → ℕ) (a : ℝ)
    (test : ∀ k : ℕ, ∃ (s : ℕ → Finset Z) (E : ℕ → Set (BondField Z)) (u : ℝ≥0∞),
      u ≠ 0 ∧ (∀ z, ∀ᶠ n in atTop, z ∉ s n) ∧ ∀ᶠ n in atTop,
        Depends (fun z ω => ω z) (s n) (E n) ∧ u ≤ bondLaw Z p (E n) ∧
        ∀ ω ∈ E n, ∀ x, size x ≤ k → ∀ rule e,
          |evaluate (G ω) rule n x e - a| ≤ errorRate k) :
    ∀ᵐ ω ∂bondLaw Z p, CommonLimit (G ω) ν a := by
  choose s E u hu hs he using test
  let F := fun (ω : BondField Z) (i : ℕ) (z : Z × Rule × Bool) =>
    evaluate (G ω) z.2.1 (ν i) z.1 z.2.2
  have hh := endpoint_of_escaping (siteBits_independent Z p) (fun z => measurable_pi_apply z)
    (X := F) (a := a) (fun z => size z.1) errorRate_zero
    (fun k i => s k (ν i)) (fun k i => E k (ν i))
    (fun k z => hν.eventually (hs k z)) (fun k => ⟨u k,hu k,by
      filter_upwards [hν.eventually (he k)] with i hi
      exact ⟨hi.1,hi.2.1,fun ω hω z hz => hi.2.2 ω hω _ hz _ _⟩⟩)
  filter_upwards [hh] with ω hω
  obtain ⟨φ,hφ,ht⟩ := hω
  exact ⟨φ,hφ,fun x rule => ⟨ht (x,rule,false),ht (x,rule,true)⟩⟩

end FiniteRange.Games.Counterexample
