import FiniteRangeAudit.Vocabulary.Games.TestProbability
import FiniteRangeAudit.Vocabulary.Shared.GameOscillation

/- Copied verbatim from `FiniteRange/Shared/GameNonconvergence.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Theorem 1.2 and the simultaneous subsequence assertion. The only
percolation inputs are X10 and X12 with the same probability and widths. -/
open Filter MeasureTheory
namespace FiniteRange.Games.Counterexample

variable {p : unitInterval} {w : ℕ → ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] {d : ℕ}

structure CounterexampleAt (p : unitInterval) (G : BondField (Site d) → Game (Site d) I J) : Prop where
  iid : IidSiteVectors (bondLaw (Site d) p) (fun ω => (G ω).reward)
  bounded : ∀ ω x i j, 0 ≤ (G ω).reward x i j ∧ (G ω).reward x i j ≤ 1
  fixed : ∃ q : I → J → Site d, ∀ ω x i j, (G ω).next x i j = x + q i j
  steps : ∀ ω (k : Fin d) x, (∃ i j, (G ω).next x i j = x + coordinateStep k) ∧
    (∃ i j, (G ω).next x i j = x - coordinateStep k)
  oscillation : ∀ᵐ ω ∂bondLaw (Site d) p, Oscillates (G ω)
  subsequences : BothEndpoints (bondLaw (Site d) p) G
  no_convergence : ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop → ∀ x rule e f,
    ¬ TendstoInMeasure (bondLaw (Site d) p) (fun j ω => evaluate (G ω) rule (ν j) x e) atTop f

end FiniteRange.Games.Counterexample
