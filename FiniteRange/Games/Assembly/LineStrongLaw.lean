import FiniteRange.Games.Assembly.LineInduction

/-! L8–L9 for a stationary law without any given shift action. Work
on the canonical law only to invoke the ergodic theorem. Order tests
are measurable in the field, and all output events pull back. -/
open MeasureTheory Set Filter FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule}

theorem lineOrder_measurable (q : I→J→ℤ) (rule : Rule) (C : ℝ) (k : ℤ) (both : Prop) :
    MeasurableSet {f | LineOrderBound q f rule C k both} := by
  have hc (n : ℕ) (x : ℤ) : Continuous (fun f => (latticeGame q f).total rule n x) := by
    simp only [Game.total,Game.evaluation_iterate]
    exact continuous_bellman_iterate (fun y i j => y+q i j) id
      (fun y i j => by simp only [id_eq]; fun_prop) rule 1 1 (fun _ _ => 0)
      (fun _ => continuous_const) n x
  simp only [LineOrderBound,setOf_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun x => MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((hc n x).sub (hc n z)).measurable measurable_const

omit [IsProbabilityMeasure μ] in
theorem LineTest.field_law (hg : Measurable g) (F : PayoffField ℤ I J → PayoffField ℤ I J)
    (hm : Measurable F) (ht : LineTest μ q (fun ω => F (g ω)) rule) :
    LineTest (μ.map g) q F rule := by
  obtain ⟨k,hk,both,ha,C,hC,ho⟩ := ht
  exact ⟨k,hk,both,ha,C,hC,(ae_map_iff hg.aemeasurable
    (hm (lineOrder_measurable q rule C k both))).mpr ho⟩

omit [IsProbabilityMeasure μ] in
theorem orientedLineTest.field_law {p : ℝ} (ht : orientedLineTest μ q g rule p)
    (hg : Measurable g) : orientedLineTest (μ.map g) q id rule p := by
  rcases ht with ht|ht
  · exact Or.inl (LineTest.field_law hg (fun f x i j => f x i j-p*(q i j:ℝ)) (by fun_prop) ht)
  exact Or.inr (LineTest.field_law hg
    (fun f x i j => f (-x) i j-(-p)*((-q i j:ℤ):ℝ)) (by fun_prop) ht)

theorem finite_range_line_convergence (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g)
    {M : ℝ} (hM : 0≤M) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hX6 : X6Pointwise (μ.map g)) {D : ℕ} (hD : 1≤D) (hm : ∀ i j, |(q i j:ℝ)|≤D)
    (rule : Rule) (s : Set ℝ) (hdense : Dense s) (hc : s.Countable)
    (ht : ∀ p∈s, orientedLineTest μ q g rule p) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      (∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h) ∧
      ∀ i : ℕ, LineBoxPower μ q g rule h i ∧ LineDiscountBoxPower μ q g rule h i := by
  letI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  obtain ⟨h,hh,hlim,hpow⟩ := line_strong_convergence (LineAction.canonical_field g hg hs hd hM hb)
    hX6 hD hm s hdense hc (fun p hp => (ht p hp).field_law hg)
  refine ⟨h,hh,ae_of_ae_map hg.aemeasurable hlim,fun i => ?_⟩
  have hp : LineBoxPower μ q g rule h i := by
    intro A B ε hA hB he
    apply (TailKind.strong i).horizons.mono _ ((hpow i).1 A B ε hA hB he)
    exact Eventually.of_forall fun n =>
      ENNReal.toReal_mono (measure_ne_top _ _) (Measure.le_map_apply hg.aemeasurable
        {f | ¬LineBoxGood q f rule h A B ε n})
  exact ⟨hp,hp.discount hm hM hb hh⟩

end
end FiniteRange.Games
