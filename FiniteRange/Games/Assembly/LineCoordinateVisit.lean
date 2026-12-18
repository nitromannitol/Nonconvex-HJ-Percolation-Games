import FiniteRange.Games.Assembly.LineCoordinateLaw
import FiniteRange.Games.Assembly.LatticeOrders
import FiniteRange.Games.Assembly.LineRecordLaw

/-! G1(i) on a rank-one translate. Use the original exact-visit
comparison for the field with the actual line coefficient folded into
each reward entry. The deterministic travel bound becomes a two-sided
integer-coordinate comparison, at every age and coefficient. -/
open MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [IsProbabilityMeasure μ] in
theorem line_coordinate_visit_order (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    {g : Ω→PayoffField (Site d) I J} {M D C : ℝ}
    (hg : StandingHypotheses μ g M) (hD : 1≤D) (hb : ∀ i j, ‖embed (q i j)‖≤D)
    (rule : Rule) (hC : 0≤C) (hf : LinearVisits q rule C)
    {D' : ℕ} (hd : ∀ i j, |(lineMoves q e i j:ℝ)|≤(D':ℝ)) :
    ∀ s : ℝ, ∃ C'≥(0:ℝ), ∀ᵐ ω ∂μ,
      LineOrderBound (lineMoves q e) (fun x i j => lineField q e origin g ω x i j-
        s*(lineMoves q e i j:ℝ)) rule C' 1 True := by
  intro s
  let B := M+(D':ℝ)*|s|
  let C' := 2*B*C*‖embed (e 1).val‖
  have hM : 0≤M := hg.bound_nonneg
  have hB : 0≤B := by dsimp [B]; positivity
  have hC' : 0≤C' := by dsimp [C']; positivity
  refine ⟨C',hC',?_⟩
  filter_upwards [hg.bounded] with ω hp n hn x z ho
  let f := fun y i j => g ω y i j-s*(lineMoves q e i j:ℝ)
  have hpay : ∀ y i j, |f y i j|≤B := by
    intro y i j
    dsimp [f,B]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    linarith only [hp y i j,mul_le_mul_of_nonneg_left (hd i j) (abs_nonneg s)]
  let X := origin+(e x).val
  let Z := origin+(e z).val
  have hXZ : Z-X∈moveGroup q := by
    have he : Z-X=(e z-e x).val := by dsimp [Z,X]; change origin+(e z).val-(origin+(e x).val)=(e z).val-(e x).val; abel
    rw [he]
    exact (e z-e x).property
  have hsp := visit_spatial_comparison q rule hC hf f hB (zero_le_one.trans hD) (show (0:ℝ)≤0 by positivity)
    hpay hb 0 (by simp) n X Z hXZ
  have hzero : sampleGame q (fun _ : Unit => f) () 0=latticeGame q f := by
    have he : (sampleGame q (fun _ : Unit => f) () 0).reward=f := by
      funext x i j
      simp [sampleGame,linearPotential]
    exact congrArg (fun g => Game.mk g (fun x i j => x+q i j)) he
  rw [hzero,mul_zero,add_zero] at hsp
  have hline (y : ℤ) :
      (latticeGame (lineMoves q e) (fun x i j => lineField q e origin g ω x i j-
        s*(lineMoves q e i j:ℝ))).total rule n y=
      (latticeGame q f).total rule n (origin+(e y).val) :=
    line_lattice_evaluation q e origin (fun _ : Unit => f) () rule 1 1 n y
  change _≤C'*|((z-x:ℤ):ℝ)|
  rw [hline x,hline z]
  apply (le_abs_self _).trans (hsp.trans_eq ?_)
  dsimp [X,Z,C']
  rw [lineCoordinate_dist]
  ring

end
end FiniteRange.Games
