import FiniteRange.Games.RankOneCoordinates
import FiniteRange.Games.Assembly.LineSlopeLipschitz

/-! G1 rank one. The actual generator coordinates of a move-group
translate, including the exact change of coefficient and both genuine
normalized evaluations. -/
open scoped RealInnerProductSpace
namespace FiniteRange.Games
noncomputable section
variable {d : ℕ} {I J Ω : Type*}

def lineMoves (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (i : I) (j : J) : ℤ :=
  e.symm (liftMove q i j)

def lineField (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (g : Ω→PayoffField (Site d) I J) : Ω→PayoffField ℤ I J :=
  fun ω x => g ω (origin+(e x).val)

def lineCoefficient (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (p : Space d) : ℝ :=
  linearPotential p (e 1).val

theorem lineCoordinate_move (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (i : I) (j : J) :
    (e (lineMoves q e i j)).val=q i j := by
  simp only [lineMoves,AddEquiv.apply_symm_apply]
  rfl

theorem lineCoordinate_step (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d)
    (x : ℤ) (i : I) (j : J) :
    origin+(e (x+lineMoves q e i j)).val=origin+(e x).val+q i j := by
  rw [map_add]
  change origin+((e x).val+(e (lineMoves q e i j)).val)=_
  rw [lineCoordinate_move]
  abel

theorem lineCoordinate_spacing (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) :
    1≤‖embed (e 1).val‖ := by
  by_contra! hn
  have hz : (e 1).val=0 := by
    funext i
    have hh := (PiLp.norm_apply_le (embed (e 1).val) i).trans_lt hn
    change |((e 1).val i:ℝ)|<1 at hh
    have hz : |(e 1).val i|<(1:ℤ) := by exact_mod_cast hh
    rw [abs_lt] at hz
    change (e 1).val i=0
    omega
  have he : e 1=0 := Subtype.ext hz
  rw [← e.map_zero] at he
  exact (one_ne_zero : (1:ℤ)≠0) (e.injective he)

theorem lineCoordinate_dist (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (origin : Site d) (x y : ℤ) :
    dist (embed (origin+(e x).val)) (embed (origin+(e y).val))=
      ‖embed (e 1).val‖*|((y-x:ℤ):ℝ)| := by
  rw [embed_add,embed_add,dist_add_left,dist_eq_norm,addEquiv_integer_embed q e x,
    addEquiv_integer_embed q e y,← sub_smul,norm_smul,Real.norm_eq_abs,Int.cast_sub,abs_sub_comm,mul_comm]

theorem lineCoordinate_tilt (q : I→J→Site d) (e : ℤ ≃+ moveGroup q) (p : Space d) (i : I) (j : J) :
    lineCoefficient q e p*(lineMoves q e i j:ℝ)=linearPotential p (q i j) := by
  have he := addEquiv_integer_embed q e (lineMoves q e i j)
  rw [lineCoordinate_move] at he
  change ⟪p, embed (e 1).val⟫ * (lineMoves q e i j:ℝ) = ⟪p, embed (q i j)⟫
  rw [he,inner_smul_right]
  ring

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem line_lattice_evaluation (q : I→J→Site d) (e : ℤ ≃+ moveGroup q)
    (origin : Site d) (g : Ω→PayoffField (Site d) I J) (ω : Ω) (rule : Rule)
    (a b : ℝ) (n : ℕ) (x : ℤ) :
    (latticeGame (lineMoves q e) (lineField q e origin g ω)).evaluation rule a b n x=
      (latticeGame q (g ω)).evaluation rule a b n (origin+(e x).val) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    change a*g ω (origin+(e x).val) i j+
      b*(latticeGame (lineMoves q e) (lineField q e origin g ω)).evaluation rule a b n (x+lineMoves q e i j)=_
    rw [ih,lineCoordinate_step]
    rfl

theorem lineTilt_coordinate_evaluation_ambient (q : I→J→Site d) (e : ℤ ≃+ moveGroup q)
    (origin : Site d) (g : Ω→PayoffField (Site d) I J) (ω : Ω) (p : Space d) (rule : Rule)
    (a b : ℝ) (n : ℕ) (x : ℤ) :
    (lineTilt (lineMoves q e) (lineField q e origin g ω) (lineCoefficient q e p)).evaluation rule a b n x=
      (sampleGame q g ω p).evaluation rule a b n (origin+(e x).val) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Game.evaluation_succ,Game.evaluation_succ,Game.bellman,Game.bellman]
    congr 1
    funext i j
    rw [lineTilt_reward,lineCoordinate_tilt]
    change a*(g ω (origin+(e x).val) i j-linearPotential p (q i j))+
      b*(lineTilt (lineMoves q e) (lineField q e origin g ω) (lineCoefficient q e p)).evaluation rule a b n
        (x+lineMoves q e i j)=_
    rw [ih,lineCoordinate_step]
    rfl

theorem lineTilt_coordinate_total_ambient (q : I→J→Site d) (e : ℤ ≃+ moveGroup q)
    (origin : Site d) (g : Ω→PayoffField (Site d) I J) (ω : Ω) (p : Space d) (rule : Rule)
    (n : ℕ) (x : ℤ) :
    (lineTilt (lineMoves q e) (lineField q e origin g ω) (lineCoefficient q e p)).total rule n x=
      (sampleGame q g ω p).total rule n (origin+(e x).val) :=
  lineTilt_coordinate_evaluation_ambient q e origin g ω p rule 1 1 n x

theorem lineTilt_coordinate_average_ambient (q : I→J→Site d) (e : ℤ ≃+ moveGroup q)
    (origin : Site d) (g : Ω→PayoffField (Site d) I J) (ω : Ω) (p : Space d) (rule : Rule)
    (n : ℕ) (x : ℤ) :
    (lineTilt (lineMoves q e) (lineField q e origin g ω) (lineCoefficient q e p)).average rule n x=
      (sampleGame q g ω p).average rule n (origin+(e x).val) := by
  unfold Game.average
  rw [lineTilt_coordinate_total_ambient]

theorem lineTilt_coordinate_discount_ambient (q : I→J→Site d) (e : ℤ ≃+ moveGroup q)
    (origin : Site d) (g : Ω→PayoffField (Site d) I J) (ω : Ω) (p : Space d) (rule : Rule)
    (rate : ℝ) (x : ℤ) :
    (lineTilt (lineMoves q e) (lineField q e origin g ω) (lineCoefficient q e p)).discountValue rule rate x=
      (sampleGame q g ω p).discountValue rule rate (origin+(e x).val) := by
  unfold Game.discountValue Game.discountTrunc
  simp_rw [lineTilt_coordinate_evaluation_ambient]

end
end FiniteRange.Games
