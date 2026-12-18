import FiniteRange.Games.Assembly.LineCaseContradiction
import FiniteRange.Games.Assembly.LineContactEvent

/-! L8. The exterior test is closed in the full product topology,
even with arbitrary real slopes. Erasing the inner field does not
affect any of the tests, by finite propagation. -/
open Set MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem line_distance (x y : ℤ) : dist x y = |((y-x:ℤ):ℝ)| := by
  rw [Int.dist_eq,Int.cast_sub,abs_sub_comm]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem line_move_distance (q : I→J→ℤ) {D : ℝ} (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (x : ℤ) (i : I) (j : J) : dist (x+q i j) x ≤ D := by
  rw [Int.dist_eq,Int.cast_add,add_sub_cancel_left]
  exact hmove i j

theorem continuous_line_average (q : I→J→ℤ) (rule : Rule) (x : ℤ) (p : ℝ) (t : ℕ) :
    Continuous (fun g : PayoffField ℤ I J =>
      ((latticeGame q g).tilt (fun z : ℤ => p*(z:ℝ))).average rule t x) := by
  simp only [Game.average,Game.total,Game.evaluation_iterate]
  apply Continuous.div_const
  refine continuous_bellman_iterate (fun y i j => y+q i j)
    (fun g : PayoffField ℤ I J => fun y i j => g y i j -
      (p*((y+q i j:ℤ):ℝ)-p*(y:ℝ))) ?_ rule 1 1 (fun _ _ => 0)
    (fun _ => continuous_const) t x
  intro y i j
  have h : Continuous (fun g : PayoffField ℤ I J => g y i j) := by fun_prop
  exact h.sub continuous_const

theorem line_exterior_closed (q : I→J→ℤ) (rule : Rule) (h : ℝ→ℝ) (D A ξ γ τ R : ℝ) :
    IsClosed {f | LineExteriorGood (latticeGame q f) rule h D A ξ γ τ R} := by
  simp only [LineExteriorGood,setOf_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun p => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_line_average q rule x p t).sub continuous_const).abs continuous_const

theorem line_exterior_local (q : I→J→ℤ) (rule : Rule) (h : ℝ→ℝ)
    {D : ℝ} (hD : 0≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) (A ξ γ τ R : ℝ)
    (f f' : PayoffField ℤ I J) (he : ∀ z : ℤ, γ*R/2 ≤ |(z:ℝ)| → f z=f' z) :
    LineExteriorGood (latticeGame q f) rule h D A ξ γ τ R ↔
      LineExteriorGood (latticeGame q f') rule h D A ξ γ τ R := by
  unfold LineExteriorGood
  refine forall_congr' fun x => forall_congr' fun p => forall_congr' fun t =>
    forall_congr' fun _ => forall_congr' fun hx => forall_congr' fun _ =>
    forall_congr' fun ht => forall_congr' fun _ => ?_
  let G := fun g => (latticeGame q g).tilt (fun z : ℤ => p*(z:ℝ))
  have heq : (G f).average rule t x = (G f').average rule t x := by
    simp only [Game.average,Game.total,Game.evaluation_iterate]
    congr 1
    apply (G f).iterate_local_congr (G f') rule 1 1 hD (line_move_distance q hmove)
      (fun _ _ _ => rfl)
    · intro z hz i j
      have hh := dist_triangle x z 0
      rw [dist_comm x z,Int.dist_eq x 0,Int.dist_eq z 0,Int.cast_zero,sub_zero,sub_zero] at hh
      simp only [G,Game.tilt,latticeGame,he z (by linarith only [hx,hh,hz,ht,abs_nonneg (x:ℝ)])]
    · intros; rfl
  dsimp [G] at heq
  rw [heq]

theorem line_exterior_restriction (q : I→J→ℤ) (g : Ω → PayoffField ℤ I J) (rule : Rule)
    (h : ℝ→ℝ) {D : ℝ} (hD : 0≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) (A ξ γ τ R : ℝ) :
    MeasurableSet[restrictionSigma g {z : ℤ | γ*R/2≤|(z:ℝ)|}]
      {ω | LineExteriorGood (latticeGame q (g ω)) rule h D A ξ γ τ R} := by
  classical
  let S := {z : ℤ | γ*R/2≤|(z:ℝ)|}
  letI : MeasurableSpace Ω := restrictionSigma g S
  let f := fun ω z => if z ∈ S then g ω z else 0
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro z
    by_cases hz : z∈S
    · simp only [f,if_pos hz]
      rw [measurable_iff_comap_le]
      exact le_iSup (fun x : S => MeasurableSpace.comap (fun ω => g ω x) inferInstance) ⟨z,hz⟩
    · simp only [f,if_neg hz]
      exact measurable_const
  have he : {ω | LineExteriorGood (latticeGame q (g ω)) rule h D A ξ γ τ R} =
      f ⁻¹' {a | LineExteriorGood (latticeGame q a) rule h D A ξ γ τ R} := by
    ext ω
    exact line_exterior_local q rule h hD hmove A ξ γ τ R (g ω) (f ω)
      (fun z hz => (if_pos (show z∈S from hz)).symm)
  rw [he]
  exact hf (line_exterior_closed q rule h D A ξ γ τ R).measurableSet

end
end FiniteRange.Games
