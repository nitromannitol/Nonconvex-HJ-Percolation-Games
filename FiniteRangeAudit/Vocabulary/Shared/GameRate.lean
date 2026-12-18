import FiniteRangeAudit.Vocabulary.Shared.Rapid
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/- Copied verbatim from `FiniteRange/Shared/GameRate.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! Games §3 and §5.3. One family of filters for the stretched-log,
strong and all inverse-logarithmic probability bounds. The weak case may
decrease its power when absorbing a fixed leading constant. -/
open Filter Real
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

inductive TailKind
  | weak
  | strong (i : ℕ)
  | inverse

namespace TailKind
variable {ι : Type*} {F : Filter ι} {T f g : ι → ℝ} {γ β : ℝ} {r : TailKind}

/-- The index i in strong i is the power minus one. -/
def accepts : TailKind → ℝ → Prop
  | weak, a => 0 < a
  | strong i, a => a = (i:ℝ)+1
  | inverse, a => a = 0

def weight (γ t : ℝ) := if γ = 0 then log (log t) else (log t)^γ

def small (r : TailKind) (F : Filter ι) (T f : ι → ℝ) :=
  ∃ γ, r.accepts γ ∧ Rapid F (fun n => weight γ (T n)) f

end TailKind
end
end FiniteRange.Games
