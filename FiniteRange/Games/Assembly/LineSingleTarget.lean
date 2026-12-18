import FiniteRange.Games.Assembly.LineVisitCost
import FiniteRange.Games.Assembly.LineAction
import FiniteRange.Games.Assembly.LineStrongLaw
import FiniteRange.Games.Assembly.VisitConcatenation

/-! L1 and L9. Fixed move arrays make a relative visiting-time bound
independent of the payoff, tilt and starting site. A positive Min target
or negative Max target gives the oriented cost comparison. -/
open Filter MeasureTheory Set
namespace FiniteRange.Games
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem lattice_hitCost_translate (q : I→J→ℤ) (g : PayoffField ℤ I J)
    (rule : Rule) (n : ℕ) (x y z : ℤ) :
    (latticeGame q g).hitCost rule (y+z) n (x+z)=
      (latticeGame q g).hitCost rule y n x := by
  let G := latticeGame q g
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    by_cases hx : x=y
    · subst x; simp
    have hxz : x+z≠y+z := by omega
    rw [G.hitCost_succ rule hxz,G.hitCost_succ rule hx]
    congr 2
    funext i j
    change G.hitCost rule (y+z) n ((x+z)+q i j)=G.hitCost rule y n (x+q i j)
    rw [show (x+z)+q i j=(x+q i j)+z by ring,ih]

theorem line_target_min_bound (q : I→J→ℤ) (rule : Rule) (m : ℤ) {C : ℝ}
    (hv : (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule 0 m C)
    (g : PayoffField ℤ I J) (x : ℤ) :
    (latticeGame q g).MinVisitBound rule x (x+m) C := by
  have h := hv.visitBound
  intro n
  have he := lattice_hitCost_translate q g rule n 0 m x
  rw [zero_add,add_comm m x] at he
  rw [he]
  exact h n

theorem line_target_max_bound (q : I→J→ℤ) (rule : Rule) (m : ℤ) {C : ℝ}
    (hv : (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule 0 m C)
    (g : PayoffField ℤ I J) (x : ℤ) :
    (latticeGame q g).reflect.MinVisitBound rule.reflect x (x+m) C := by
  let q' : J→I→ℤ := fun j i => q i j
  let g' : PayoffField ℤ J I := fun x j i => -g x i j
  have h := hv.reflect.visitBound
  intro n
  have he := lattice_hitCost_translate q' g' rule.reflect n 0 m x
  rw [zero_add,add_comm m x] at he
  change (latticeGame q' g').hitCost rule.reflect (x+m) n x≤C
  rw [he]
  exact h n

def OrientedTarget (q : I→J→ℤ) (rule : Rule) (m : ℤ) (C : ℝ) : Prop :=
  (latticeGame q (fun _ _ _ => 0)).ForcesMinVisit rule 0 m C ∨
  (latticeGame q (fun _ _ _ => 0)).ForcesMaxVisit rule 0 (-m) C

theorem line_target_total_cost (q : I→J→ℤ) (rule : Rule) (m : ℤ) {C M : ℝ}
    (hv : OrientedTarget q rule m C) (hM : 0≤M)
    (g : PayoffField ℤ I J) (hg : ∀ x i j, |g x i j|≤M) (n : ℕ) (x : ℤ) :
    (latticeGame q g).total rule n x≤(latticeGame q g).total rule n (x+m)+2*M*C := by
  rcases hv with hv|hv
  · have h := (latticeGame q g).total_steer_min_of_visit rule hM hg x (x+m) C
      (line_target_min_bound q rule m hv g x) n
    linarith
  · have hb := line_target_max_bound q rule (-m) hv g (x+m)
    rw [show x+m+-m=x by ring] at hb
    have h := (latticeGame q g).total_steer_max_of_visit rule hM hg (x+m) x C hb n
    linarith

theorem line_target_resolvent_cost (q : I→J→ℤ) (rule : Rule) (m : ℤ) {C M δ : ℝ}
    (hv : OrientedTarget q rule m C) (hM : 0≤M) (hδ : 0<δ)
    (g : PayoffField ℤ I J) (hg : ∀ x i j, |g x i j|≤M) (x : ℤ) :
    (latticeGame q g).resolvent rule δ x-(latticeGame q g).resolvent rule δ (x+m)≤2*M*C := by
  rcases hv with hv|hv
  · exact (latticeGame q g).resolvent_steer_min_of_visit rule hδ hM hg
      (line_target_min_bound q rule m hv g x)
  · have hb := line_target_max_bound q rule (-m) hv g (x+m)
    rw [show x+m+-m=x by ring] at hb
    exact (latticeGame q g).resolvent_steer_max_of_visit rule hδ hM hg hb

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem line_oriented_target_fixed (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    {a : LineAction μ} {M C : ℝ} (hf : a.Field g M) (hX6 : X6Pointwise μ)
    {m : ℤ} (hm : 0<m) (hC : 0≤C) (hv : OrientedTarget q rule m C)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) :
    ∃ h : ℝ, ∀ᵐ ω ∂μ, LineFixedConvergence (latticeGame q (g ω)) rule h := by
  have hcost : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x,
      (latticeGame q (g ω)).resolvent rule θ x-
        (latticeGame q (g ω)).resolvent rule θ (x+m)≤2*M*C :=
    hf.bounded.mono fun ω hw θ hθ x => line_target_resolvent_cost q rule m hv hf.nonneg
      (by exact_mod_cast hθ) (g ω) hw x
  obtain ⟨h,_,hh⟩ := stationary_line_qualitative (a.T 1) (a.T m) (a.pres _)
    (a.erg m hm.ne') (fun k => a.T k)
    (fun n => by simpa only [mul_one] using (a.pos 1 n).symm)
    (fun n => by simpa only [mul_one] using (a.neg 1 n).symm)
    hX6 q g rule (fun _ _ => 2*M*C) line_distance hf.nonneg hm (a.pos m) (a.neg m)
    hD hmove hf.measurable hf.bounded (Eventually.of_forall fun ω k x i j => by rw [hf.cov])
    (Eventually.of_forall fun _ _ _ => rfl) (fun _ => integrable_const _)
    (Eventually.of_forall fun _ _ => by have := hf.nonneg; positivity)
    (hcost.mono fun _ hw => ⟨1,zero_lt_one,fun θ hθ _ x => hw θ hθ x⟩)
  exact ⟨h,hh⟩

theorem line_oriented_target_qualitative (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule)
    {a : LineAction μ} {M C : ℝ} (hf : a.Field g M) (hX6 : X6Pointwise μ)
    {m : ℤ} (hm : 0<m) (hC : 0≤C) (hv : OrientedTarget q rule m C)
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D) :
    ∃ h : ℝ→ℝ, LipschitzWith (D:NNReal) h ∧
      ∀ᵐ ω ∂μ, LineCompactConvergence (lineTilt q (g ω)) rule h := by
  obtain ⟨s,hcs,hds⟩ := TopologicalSpace.exists_countable_dense ℝ
  apply line_common_slope_convergence q g rule hmove hf.nonneg hf.bounded s hds hcs
  intro p _
  simpa only [lineTilt_as_lattice] using
    line_oriented_target_fixed q (fun ω x i j => g ω x i j-p*(q i j:ℝ)) rule
      (hf.tilt q hmove p) hX6 hm hC hv hD hmove

theorem line_oriented_generator_order (q : I→J→ℤ) (rule : Rule) {C M : ℝ}
    (hv : OrientedTarget q rule 1 C) (_hC : 0≤C) (hM : 0≤M)
    (g : PayoffField ℤ I J) (hg : ∀ x i j, |g x i j|≤M) :
    LineOrderBound q g rule (2*M*C) 1 False := by
  intro n hn x z hz
  have hv' : 1≤z-x := hz.elim id (fun h => h.1.elim)
  let k := (z-x).toNat
  have hk : (k:ℤ)=z-x := Int.toNat_of_nonneg (by omega)
  let F := (latticeGame q g).total rule n
  have hend : ∀ l : ℕ, F x-F (x+l)≤2*M*C*l := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have hh := line_target_total_cost q rule 1 hv hM g hg n (x+(l:ℤ))
      change F (x+(l:ℤ))≤F (x+(l:ℤ)+1)+2*M*C at hh
      rw [Nat.cast_succ,Nat.cast_succ,← add_assoc]
      linarith
  have hf := hend k
  rw [hk,show x+(z-x)=z by ring] at hf
  have hk' : (k:ℝ)=((z-x:ℤ):ℝ) := by exact_mod_cast hk
  rw [abs_of_nonneg (by exact_mod_cast (show 0≤z-x by omega)),← hk']
  exact hf

end
end FiniteRange.Games
