import FiniteRangeAudit.Vocabulary.Shared.GameEndpoint

/- Copied verbatim from `FiniteRange/Shared/CommonSubsequences.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! C5. The event may depend on the prescribed sequence. The two subsequences
on that event work for both evaluations at every start under all three rules. -/
open Filter Set MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace FiniteRange.Games.Counterexample

variable {Z I J : Type*} [AddCommGroup Z] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def CommonLimit (G : Game Z I J) (ν : ℕ → ℕ) (a : ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x rule,
    Tendsto (fun j => G.average rule (ν (φ j)) x) atTop (𝓝 a) ∧
    Tendsto (fun j => G.discountValue rule (1 / (ν (φ j) : ℝ)) x) atTop (𝓝 a)

end FiniteRange.Games.Counterexample
