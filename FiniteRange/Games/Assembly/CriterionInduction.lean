import FiniteRange.Games.Assembly.BoundaryCriterion
import FiniteRange.Games.Assembly.LevelConvergence

/-! H1, H10 and H11. Reflect the boundary proposition and close the
level gap. Strong classes use their own data at every lower power. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

def TailKind.through (r : TailKind) (P : TailKind → Prop) :=
  P r ∧ ∀ i j : ℕ, r = .strong i → j < i → P (.strong j)

theorem TailKind.through_induction {P Q : TailKind → Prop}
    (step : ∀ r, P r → (∀ i, r = .strong (i+1) → Q (.strong i)) → Q r)
    (r : TailKind) (h : r.through P) : Q r := by
  cases r with
  | weak => exact step _ h.1 (by intro i hi; cases hi)
  | inverse => exact step _ h.1 (by intro i hi; cases hi)
  | strong n =>
    induction n with
    | zero => exact step _ h.1 (by intro i hi; cases hi)
    | succ n ih =>
      apply step _ h.1
      intro i hi
      cases hi
      exact ih ⟨h.2 _ _ rfl (Nat.lt_succ_self _),
        fun j k hj hk => h.2 _ k rfl (by cases hj; omega)⟩

namespace TranslateModel
variable {X I J Ω E ι : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d)

omit [IsProbabilityMeasure μ] in
private theorem eq_of_fields {n : TranslateModel X I J μ d}
    (hm : m.moves = n.moves) (hr : m.rule = n.rule) (hd : m.D = n.D)
    (he : m.embed = n.embed) (hg : m.g = n.g) (hp : m.ρ = n.ρ) : m = n := by
  cases m
  cases n
  dsimp only at hm hr hd he hg hp
  subst_vars
  rfl

omit [IsProbabilityMeasure μ] in
theorem reverse_twice : m.reverse.reverse = m := by
  refine eq_of_fields _ rfl ?_ rfl rfl ?_ rfl
  · change m.rule.reflect.reflect = m.rule
    cases m.rule <;> rfl
  · funext ω x i j
    exact neg_neg _

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (pos : X →+ E)

theorem reverse_floor (r : TailKind) :
    m.reverse.floorLevel pos r = reflect (m.level pos r) := by
  rw [floorLevel,reverse_twice]

theorem reverse_level (r : TailKind) :
    m.reverse.level pos r = reflect (m.floorLevel pos r) := by
  funext p
  simp only [floorLevel,reflect,neg_neg]

theorem prior_reverse {r : TailKind} (h : m.Prior pos r) : m.reverse.Prior pos r := by
  intro i hi p
  rw [m.reverse_level,m.reverse_floor,show m.level pos (.strong i) = m.floorLevel pos (.strong i)
    from funext (h i hi)]

variable [FiniteDimensional ℝ E] [Fintype ι] (basis : Module.Basis ι ℝ E)

def Criterion (r : TailKind) : Prop :=
  ((∃ e, m.symbolAt pos e ≠ 0) ∨ m.GapBound pos r) ∧
  Dense {q | m.LowBall (projectedPotential pos q)} ∧
  Dense {q | m.reverse.LowBall (projectedPotential pos q)} ∧
  m.ContactCase pos basis r ∧ m.reverse.ContactCase pos (basis.map (LinearEquiv.neg ℝ)) r

theorem levels_equal [Nontrivial E] (hdist : ∀ x y, dist x y = ‖pos x-pos y‖)
    (hcover : CoversSpace pos) (hrank : 1 < Module.rank ℝ E)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M)
    {r : TailKind} (hc : r.through (m.Criterion pos basis)) :
    m.level pos r = m.floorLevel pos r := by
  apply TailKind.through_induction (Q:=fun s => m.level pos s = m.floorLevel pos s) _ r hc
  rintro s ⟨hg,hd,hd',hl,hr⟩ ih
  have hp : m.Prior pos s := fun i hi => congrFun (ih i hi)
  have hl' := m.boundary pos basis hdist hcover hrank hM h hp hd' hl
  have hr' := m.reverse.boundary pos (basis.map (LinearEquiv.neg ℝ)) hdist hcover hrank hM (m.reverse_pay h)
    (m.prior_reverse pos hp) (by rw [m.reverse_twice]; exact hd) hr
  rw [m.reverse_floor,m.reverse_level] at hr'
  exact m.levels_equal_of_boundary pos hdist hM h hg hd hd' hl' hr'

end TranslateModel
end
end FiniteRange.Games
