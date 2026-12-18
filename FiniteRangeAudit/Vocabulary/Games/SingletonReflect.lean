import FiniteRangeAudit.Vocabulary.Games.SingletonHorizon

/- Copied verbatim from `FiniteRange/Games/SingletonReflect.lean` for the comparator: the declarations
that the restated main theorems use, with the instances and notations needed to
read them. Other declarations of that file are omitted. -/

/-! O2: reflection transports the actual singleton Max game to the
active Max model, including both sequential orders and the fair rule. -/

open MeasureTheory Filter
open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

universe u v

variable {Ω : Type*} {I : Type u} {J : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def reflectedField (g : Ω → PayoffField (Site d) I J) : Ω → PayoffField (Site d) J I :=
  fun ω x j i => -g ω x i j

end
end FiniteRange.Games
