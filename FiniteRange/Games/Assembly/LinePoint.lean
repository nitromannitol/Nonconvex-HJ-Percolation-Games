import FiniteRange.Games.Assembly.LineStageTransfer

/-! L8. Apply the upper estimate to the original and reversed game.
The initial comparison can point in either direction at each coefficient. -/
open MeasureTheory Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule} {h : ℝ→ℝ} {i D : ℕ}
  {a : LineAction μ} {M : ℝ}

theorem LineTest.point (ht : LineTest μ q g rule)
    (hf : a.Field g M) (hX6 : X6Pointwise μ) (hD : 1≤D)
    (hmove : ∀ i j, |(q i j:ℝ)|≤D) (hl : LineStage μ q g rule h i)
    {ε : ℝ} (hε : 0<ε) :
    (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | ε < |(latticeGame q (g ω)).average rule n 0-h 0|}) := by
  let R := (TailKind.strong i).horizons
  have hh : ∀ᶠ z in R.good μ, (latticeGame q (g z.2)).average rule z.1 0≤h 0+ε := by
    rw [R.eventually_pair μ]
    simpa only [not_le] using! ht.upper hf hX6 hD hmove hl hε
  have hg : ∀ᶠ z in R.good μ, (latticeGame (dualMoves q) (dualPay g z.2)).average
      rule.reflect z.1 0≤ -h 0+ε := by
    rw [R.eventually_pair μ]
    have hm : ∀ j k, |(dualMoves q j k:ℝ)|≤D := fun j k => by
      rw [dualMoves,Int.cast_neg,abs_neg]; exact hmove k j
    simpa only [not_le] using! ht.dual.upper hf.dual hX6 hD hm hl.dual hε
  have hp : ∀ᶠ z in R.good μ, |(latticeGame q (g z.2)).average rule z.1 0-h 0|≤ε := by
    filter_upwards [hh,hg] with z hu hv
    unfold dualMoves dualPay Game.average at hv
    rw [lattice_reverse_coordinate_total,neg_zero,neg_div] at hv
    unfold Game.average at hu ⊢
    exact abs_le.mpr ⟨by linarith only [hv],by linarith only [hu]⟩
  simpa only [not_le] using! (R.eventually_pair μ).mp hp

def orientedLineTest (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (rule : Rule) (p : ℝ) : Prop :=
  LineTest μ q (fun ω x i j => g ω x i j-p*(q i j:ℝ)) rule ∨
  LineTest μ (fun i j => -q i j) (fun ω x i j => g ω (-x) i j-(-p)*((-q i j:ℤ):ℝ)) rule

theorem orientedLineTest.point {p : ℝ} (ht : orientedLineTest μ q g rule p)
    (hf : a.Field g M) (hX6 : X6Pointwise μ) (hD : 1≤D)
    (hmove : ∀ i j, |(q i j:ℝ)|≤D) (hl : LineStage μ q g rule h i)
    {ε : ℝ} (hε : 0<ε) :
    (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | ε < |(lineTilt q (g ω) p).average rule n 0-h p|}) := by
  rcases ht with ht|ht
  · simpa only [lineTilt_as_lattice,add_zero] using
      ht.point (hf.tilt q hmove p) hX6 hD hmove (hl.tilt p) hε
  · have hm : ∀ j k, |((-q j k:ℤ):ℝ)|≤D := fun j k => by
      rw [Int.cast_neg,abs_neg]; exact hmove j k
    have hh := ht.point (hf.flip.tilt _ hm (-p)) hX6 hD hm (hl.flip.tilt (-p)) hε
    have he (ω : Ω) (n : ℕ) :
        (latticeGame (fun i j => -q i j)
          (fun x i j => g ω (-x) i j-(-p)*((-q i j:ℤ):ℝ))).average rule n 0 =
        (lineTilt q (g ω) p).average rule n 0 := by
      rw [← lineTilt_as_lattice,lineTilt_coordinate_average,neg_zero]
    simpa only [he,add_zero,neg_neg] using hh

end
end FiniteRange.Games
