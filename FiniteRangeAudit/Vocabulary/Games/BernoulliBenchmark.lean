import FiniteRangeAudit.Vocabulary.Games.Criteria
import FiniteRangeAudit.Vocabulary.Games.RandomField
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Copied verbatim from `FiniteRange/Games/BernoulliBenchmark.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! G3: the single common i.i.d. uniform-label sample space realizes
all Bernoulli densities simultaneously as scalar site-vector payments.
Both players' action sets are Bool and their separate signed moves
are the two axis generators. -/

open MeasureTheory ProbabilityTheory Set

namespace FiniteRange.Games

noncomputable section

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

def uniformLabels (X : Type*) : Measure (X → ℝ) := Measure.infinitePi (fun _ : X => unitUniform)

def densityPayment (θ : ℝ) (u : ℝ) : SiteVector Bool Bool :=
  fun _ _ => if u≤θ then 1 else 0

def densityField (θ : ℝ) (ω : Site 2 → ℝ) : PayoffField (Site 2) Bool Bool :=
  fun x => densityPayment θ (ω x)

/-- Max's vertical and Min's horizontal moves in the benchmark. -/
def verticalStep : Site 2 := fun i => if i=1 then 1 else 0

def horizontalStep : Site 2 := fun i => if i=0 then 1 else 0

def benchmarkMoves : Bool → Bool → Site 2 := separatedMoves verticalStep horizontalStep

end
end FiniteRange.Games
