import FiniteRange.Games.Assembly.LineTest
import FiniteRange.Games.Assembly.LineSlopePower
import FiniteRange.Games.Assembly.LineOrientation

/-! L8. Recenter slopes, reverse coordinates and exchange roles
without changing the exponent or the underlying event space. -/
open MeasureTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {Ω I J K L : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype K] [Nonempty K] [Fintype L] [Nonempty L]
  {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule} {h : ℝ→ℝ} {i : ℕ}

theorem LineStage.transfer (hl : LineStage μ q g rule h i)
    {u : K→L→ℤ} {f : Ω→PayoffField ℤ K L} {r : Rule} {v : ℝ→ℝ}
    (hc : ∀ B>0, ∃ B'>0, ∀ ω A ε n,
      LineBoxGood q (g ω) rule h A B' ε n → LineBoxGood u (f ω) r v A B ε n) :
    LineStage μ u f r v i := by
  constructor
  · filter_upwards [hl.1] with ω hw A B ε hA hB he
    obtain ⟨B',hb',htr⟩ := hc B hB
    exact (hw A B' ε hA hb' he).mono (fun n => htr ω A ε n)
  · intro j hij A B ε hA hB he
    obtain ⟨B',hb',htr⟩ := hc B hB
    apply (TailKind.strong j).horizons.mono _ (hl.2 j hij A B' ε hA hb' he)
    exact Eventually.of_forall fun n => measureReal_mono (fun ω => mt (htr ω A ε n))

theorem LineStage.tilt (hl : LineStage μ q g rule h i) (p : ℝ) :
    LineStage μ q (fun ω x j k => g ω x j k-p*(q j k:ℝ)) rule (fun s => h (p+s)) i := by
  apply hl.transfer
  intro B hB
  refine ⟨|p|+B,by positivity,?_⟩
  intro ω A ε n hw x s hx hs
  have hh := hw x (p+s) hx ((abs_add_le _ _).trans (add_le_add le_rfl hs))
  have he : lineTilt q (fun y j k => g ω y j k-p*(q j k:ℝ)) s =
      lineTilt q (g ω) (p+s) := by
    rw [lineTilt_as_lattice,lineTilt_as_lattice]
    congr 1
    funext y j k
    ring
  change |(lineTilt q _ s).average rule n x-h (p+s)|≤ε
  rwa [he]

theorem LineStage.flip (hl : LineStage μ q g rule h i) :
    LineStage μ (fun j k => -q j k) (fun ω x => g ω (-x)) rule (fun s => h (-s)) i := by
  apply hl.transfer
  intro B hB
  refine ⟨B,hB,?_⟩
  intro ω A ε n hw x s hx hs
  have hh := hw (-x) (-s) (by rwa [Int.cast_neg,abs_neg]) (by rwa [abs_neg])
  have he := lineTilt_coordinate_average q (g ω) rule (-s) n x
  rw [neg_neg] at he
  change |(lineTilt (fun j k => -q j k) (fun y => g ω (-y)) s).average rule n x-h (-s)|≤ε
  rwa [he]

def dualPay (g : Ω→PayoffField ℤ I J) (ω : Ω) (x : ℤ) (j : J) (k : I) :=
  -g ω (-x) k j

theorem LineStage.dual (hl : LineStage μ q g rule h i) :
    LineStage μ (dualMoves q) (dualPay g) rule.reflect (fun s => -h s) i := by
  apply hl.transfer
  intro B hB
  refine ⟨B,hB,?_⟩
  intro ω A ε n hw x s hx hs
  have hh : |(lineTilt q (g ω) s).average rule n (-x)-h s|≤ε :=
    hw (-x) s (by rwa [Int.cast_neg,abs_neg]) hs
  change |(lineTilt (dualMoves q) (dualPay g ω) s).average rule.reflect n x- -h s|≤ε
  rw [lineTilt_as_lattice,Game.average]
  have he : (fun y j k => dualPay g ω y j k-s*(dualMoves q j k:ℝ)) =
      (fun y j k => -(g ω (-y) k j-s*(q k j:ℝ))) := by
    funext y j k
    simp only [dualMoves,dualPay,Int.cast_neg]
    ring
  rw [he]
  unfold dualMoves
  rw [lattice_reverse_coordinate_total q
    (fun y j k => g ω y j k-s*(q j k:ℝ)),neg_div,neg_sub_neg,abs_sub_comm]
  rwa [lineTilt_as_lattice,Game.average] at hh

omit [IsProbabilityMeasure μ] in
theorem LineTest.dual (ht : LineTest μ q g rule) :
    LineTest μ (dualMoves q) (dualPay g) rule.reflect := by
  obtain ⟨k,hk,both,ha,C,hC,ho⟩ := ht
  refine ⟨k,hk,both,ha.dual,C,hC,?_⟩
  filter_upwards [ho] with ω hw n hn x z hx
  have hh := hw n hn (-z) (-x) (by simpa only [neg_sub_neg] using hx)
  simp only [neg_sub_neg] at hh
  unfold dualPay dualMoves
  rwa [lattice_reverse_coordinate_total,lattice_reverse_coordinate_total,neg_sub_neg]

end
end FiniteRange.Games
