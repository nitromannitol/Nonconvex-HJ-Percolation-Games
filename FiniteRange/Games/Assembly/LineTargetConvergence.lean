import FiniteRange.Games.Assembly.LineSingleTarget

/-! L1/L9. Any signed nonzero relative target gives qualitative
convergence on a finite-range generator line. A signed generator gives
every strong deviation class, including the public fair order. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lattice_hitCost_flip (q : I→J→ℤ) (rule : Rule) (n : ℕ) (x y : ℤ) :
    (latticeGame (fun i j => -q i j) (fun _ _ _ => 0)).hitCost rule (-y) n (-x)=
      (latticeGame q (fun _ _ _ => 0)).hitCost rule y n x := by
  let G := latticeGame q (fun _ _ _ => (0:ℝ))
  let H := latticeGame (fun i j => -q i j) (fun _ _ _ => (0:ℝ))
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x=y
    · subst x; simp
    have hneg : -x≠-y := by omega
    rw [H.hitCost_succ rule hneg,G.hitCost_succ rule hx]
    congr 2
    funext i j
    change H.hitCost rule (-y) n (-x+-q i j)=G.hitCost rule y n (x+q i j)
    rw [show -x+-q i j= -(x+q i j) by ring,ih]

theorem OrientedTarget.flip {q : I→J→ℤ} {rule : Rule} {m : ℤ} {C : ℝ}
    (h : OrientedTarget q rule m C) : OrientedTarget (fun i j => -q i j) rule (-m) C := by
  rcases h with h|h
  · left
    apply Game.MinVisitBound.forces
    intro n
    have he := lattice_hitCost_flip q rule n 0 m
    rw [neg_zero] at he
    rw [he]
    have hv := h.visitBound
    exact hv n
  · right
    apply Game.ForcesMinVisit.toMax
    apply Game.MinVisitBound.forces
    intro n
    have hv := h.reflect.visitBound
    have hb := hv n
    change (latticeGame (fun j i => q i j) (fun _ _ _ => 0)).hitCost rule.reflect (-m) n 0≤C at hb
    change (latticeGame (fun j i => -q i j) (fun _ _ _ => 0)).hitCost rule.reflect (- -m) n 0≤C
    have he := lattice_hitCost_flip (fun j i => q i j) rule.reflect n 0 (-m)
    rw [neg_zero] at he
    rwa [he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem line_target_fixed_any (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    {a : LineAction μ} {M C : ℝ} (hf : a.Field g M) (hX6 : X6Pointwise μ)
    {m : ℤ} (hm : m≠0) (hC : 0≤C) (hv : OrientedTarget q rule m C)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) :
    ∃ h : ℝ, ∀ᵐ ω ∂μ, LineFixedConvergence (latticeGame q (g ω)) rule h := by
  by_cases hp : 0<m
  · exact line_oriented_target_fixed q g rule hf hX6 hp hC hv hD hmove
  have hm' : 0< -m := by omega
  have hmove' : ∀ i j, |((-q i j:ℤ):ℝ)|≤D := by
    intro i j; rw [Int.cast_neg,abs_neg]; exact hmove i j
  obtain ⟨h,hh⟩ := line_oriented_target_fixed (fun i j => -q i j) (fun ω x => g ω (-x))
    rule hf.flip hX6 hm' hC hv.flip hD hmove'
  refine ⟨h,hh.mono fun ω hw => ?_⟩
  rw [← lineTilt_zero q (g ω)]
  apply lineFixedConvergence_coordinate q (g ω) rule 0 h
  rwa [neg_zero,lineTilt_zero]

theorem finite_range_single_target_qualitative (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g)
    {M C : ℝ} (hM : 0≤M) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hX6 : X6Pointwise (μ.map g)) {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (rule : Rule) {m : ℤ} (hm : m≠0) (hC : 0≤C) (hv : OrientedTarget q rule m C) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      ∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h := by
  letI : IsProbabilityMeasure (μ.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hf := LineAction.canonical_field g hg hs hd hM hb
  obtain ⟨s,hcs,hds⟩ := TopologicalSpace.exists_countable_dense ℝ
  have hc : ∀ p∈s, ∃ h : ℝ, ∀ᵐ f ∂(μ.map g), LineFixedConvergence (lineTilt q f p) rule h := by
    intro p _
    simpa only [lineTilt_as_lattice,id_eq] using
      line_target_fixed_any q (fun f x i j => f x i j-p*(q i j:ℝ)) rule
        (hf.tilt q hmove p) hX6 hm hC hv hD hmove
  obtain ⟨h,hh,ha⟩ := line_common_slope_convergence q id rule hmove hM hf.bounded s hds hcs hc
  exact ⟨h,hh,ae_of_ae_map hg.aemeasurable ha⟩

theorem finite_range_signed_generator_strong (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (hd : FiniteRangeDependence dist μ g)
    {M C : ℝ} (hM : 0≤M) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hX6 : X6Pointwise (μ.map g)) {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (rule : Rule) (hC : 0≤C) (hv : OrientedTarget q rule 1 C ∨ OrientedTarget q rule (-1) C) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      (∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h) ∧
      ∀ i : ℕ, LineBoxPower μ q g rule h i ∧ LineDiscountBoxPower μ q g rule h i := by
  obtain ⟨s,hcs,hds⟩ := TopologicalSpace.exists_countable_dense ℝ
  apply finite_range_line_convergence q g hg hs hd hM hb hX6 hD hmove rule s hds hcs
  intro p _
  let B := M+(D:ℝ)*|p|
  have hB : 0≤B := by dsimp [B]; positivity
  rcases hv with hv|hv
  · left
    refine ⟨1,le_rfl,False,fun _ _ _ _ => rfl,2*B*C,by positivity,?_⟩
    filter_upwards [hb] with ω hw
    apply line_oriented_generator_order q rule hv hC hB
    intro x i j
    dsimp [B]
    exact (abs_sub _ _).trans (by rw [abs_mul]; linarith only [hw x i j, mul_le_mul_of_nonneg_left (hmove i j) (abs_nonneg p)])
  · right
    have hf : OrientedTarget (fun i j => -q i j) rule 1 C := by simpa using hv.flip
    refine ⟨1,le_rfl,False,fun _ _ _ _ => rfl,2*B*C,by positivity,?_⟩
    filter_upwards [hb] with ω hw
    apply line_oriented_generator_order (fun i j => -q i j) rule hf hC hB
    intro x i j
    dsimp [B]
    rw [Int.cast_neg,neg_mul_neg]
    exact (abs_sub _ _).trans (by rw [abs_mul]; linarith only [hw (-x) i j, mul_le_mul_of_nonneg_left (hmove i j) (abs_nonneg p)])

end
end FiniteRange.Games
