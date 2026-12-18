import FiniteRange.Games.Assembly.LineFairCases
import FiniteRange.Games.Assembly.LineUpperPower
import FiniteRange.Games.Assembly.LineAction
import FiniteRange.Games.Assembly.LineTieCorrectionRate

/-! L8–9. The tested one-sided comparison suffices in each of the
permitted cases. Use the affine reverse bound for nonzero drift
and the triangular correction only in the symmetric nonzero case. -/
open Set MeasureTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule} {M : ℝ}

def LineTest (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule) : Prop :=
  ∃ k : ℤ, 1≤k ∧ ∃ both : Prop, LineAdmissible rule q k both ∧
    ∃ C≥(0:ℝ), ∀ᵐ ω ∂μ, LineOrderBound q (g ω) rule C k both

def LineStage (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (rule : Rule) (h : ℝ→ℝ) (i : ℕ) : Prop :=
  LineBoxLimit μ q g rule h ∧ ∀ j, i=j+1 → LineBoxPower μ q g rule h j

theorem LineStage.exterior {h : ℝ→ℝ} {i : ℕ} (hl : LineStage μ q g rule h i)
    (hg : Measurable g) (D : ℝ) : LineExteriorPower μ q g rule h D i := by
  cases i with
  | zero => exact hl.1.exterior hg D
  | succ j => exact (hl.2 j rfl).exterior D

theorem LineTest.upper {a : LineAction μ} (ht : LineTest μ q g rule)
    (hf : a.Field g M) (hX6 : X6Pointwise μ) {D : ℕ} (hD : 1≤D)
    (hmove : ∀ i j, |(q i j:ℝ)|≤D) {h : ℝ→ℝ} {i : ℕ} (hl : LineStage μ q g rule h i)
    {ε : ℝ} (hε : 0<ε) :
    (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | h 0+ε < (latticeGame q (g ω)).average rule n 0}) := by
  obtain ⟨k,hk,both,ha,C,hC,ho⟩ := ht
  by_cases hz : matrixValue rule (fun i j => (q i j:ℝ))=0
  · refine line_upper_power q g rule h hf.measurable hf.stationary hf.dep hD hmove hk both hC
      hf.nonneg hf.bounded ho hl.1 i (hl.exterior hf.measurable D) ?_ hε
    intro hn B hB b c hbc
    obtain ⟨r,hr,hu,hv⟩ := line_symmetric_moves ha hn hz
    exact line_tie_correction_tail q g hf.measurable hf.nonneg hB hbc hk hf.bounded hr hu hv
      hf.dep (a.T r) (a.erg _ (by exact_mod_cast hr.ne')) hX6 (fun j => a.T j) a.pres
      (a.pos _) (a.neg _) (Eventually.of_forall fun ω j x i l => by rw [hf.cov]) i
  obtain ⟨B,hB,hrev⟩ := lineOrder_drift q g rule hf.nonneg hC (Nat.cast_nonneg D)
    hf.bounded hmove hk hz ho
  exact line_upper_power q g rule h hf.measurable hf.stationary hf.dep hD hmove hk True hB
    hf.nonneg hf.bounded hrev hl.1 i (hl.exterior hf.measurable D)
    (fun hn => (hn.2.1 trivial).elim) hε

end
end FiniteRange.Games
