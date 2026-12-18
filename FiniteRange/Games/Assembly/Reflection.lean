import FiniteRange.Games.Assembly.PointLevels

/-! H1–H2. Exchange the players and negate each reward, preserving
the spatial field law assumptions and the physical announcement order. -/
open Filter MeasureTheory ProbabilityTheory
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
  (m : TranslateModel X I J μ d)

private def rev (g : PayoffField X I J) : PayoffField X J I := fun x j i => -g x i j

private theorem rev_vector : Measurable (fun f : I → J → ℝ => fun j i => -f i j) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_pi_iff.mpr
  intro i
  have hi : Measurable fun f : I → J → ℝ => f i := measurable_pi_apply i
  have hj : Measurable fun f : I → J → ℝ => f i j := (measurable_pi_apply j).comp hi
  exact hj.neg

omit [AddCommGroup X] [MetricSpace X] in
private theorem rev_measurable : Measurable (rev (X:=X) (I:=I) (J:=J)) := by
  apply measurable_pi_iff.mpr
  intro x
  have hx : Measurable fun f : PayoffField X I J => f x := measurable_pi_apply x
  exact (rev_vector (I:=I) (J:=J)).comp hx

private theorem rev_sigma (A : Set X) :
    restrictionSigma (rev ∘ m.g) A ≤ restrictionSigma m.g A := by
  apply iSup_le
  intro x
  apply le_trans _ (le_iSup (fun y : A =>
    MeasurableSpace.comap (fun ω => m.g ω y) inferInstance) x)
  have hv := measurable_iff_comap_le.mp (rev_vector (I:=I) (J:=J))
  simpa only [MeasurableSpace.comap_comp,Function.comp_def,rev] using! MeasurableSpace.comap_mono (g := fun ω => m.g ω x) hv

def reverse : TranslateModel X J I μ d where
  moves j i := m.moves i j
  rule := m.rule.reflect
  D := m.D
  one_le := m.one_le
  jump x j i := m.jump x i j
  shift := m.shift
  finite := m.finite
  embed := m.embed
  iso := m.iso
  g := rev ∘ m.g
  measurable := rev_measurable.comp m.measurable
  stationary := by
    intro x
    let g' := fun ω y => m.g ω (y+x)
    have hg : Measurable g' := measurable_pi_iff.mpr fun y =>
      (measurable_pi_apply (y+x)).comp m.measurable
    change Measure.map (rev ∘ g') μ = Measure.map (rev ∘ m.g) μ
    rw [← Measure.map_map rev_measurable hg,← Measure.map_map rev_measurable m.measurable,
      show Measure.map g' μ = Measure.map m.g μ from m.stationary x]
  ρ := m.ρ
  range_nonneg := m.range_nonneg
  indep A B h := indep_of_indep_of_le (m.indep A B h) (m.rev_sigma A) (m.rev_sigma B)

theorem reverse_pay {M : ℝ} (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) :
    ∀ᵐ ω ∂μ, ∀ x j i, |m.reverse.g ω x j i| ≤ M := by
  filter_upwards [h] with ω hω x j i
  exact (abs_neg _).trans_le (hω x i j)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem reverse_mean (pos : X →+ E) (p : E) (n : ℕ) (x : X) (ω : Ω) :
    m.reverse.mean (projectedPotential pos p) n x ω =
    -m.mean (projectedPotential pos (-p)) n x ω := by
  have he : (m.reverse.game ω).tilt (projectedPotential pos p) =
      ((m.game ω).tilt (projectedPotential pos (-p))).reflect := by
    unfold Game.reflect Game.tilt
    congr 1
    funext y j i
    change -m.g ω y i j - (projectedPotential pos p (y+m.moves i j)-projectedPotential pos p y) =
      -(m.g ω y i j - (projectedPotential pos (-p) (y+m.moves i j)-projectedPotential pos (-p) y))
    simp only [projectedPotential,AddMonoidHom.coe_mk,ZeroHom.coe_mk,inner_neg_left]
    ring
  unfold mean Game.average Game.total
  rw [he,show m.reverse.rule = m.rule.reflect from rfl,Game.evaluation_reflect,neg_div]

variable [IsProbabilityMeasure μ]

theorem reverse_upper (pos : X →+ E) {M : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) (r : TailKind) (p : E) :
    m.reverse.siteUpper pos r p = -m.siteLower pos r (-p) := by
  unfold siteUpper siteLower
  rw [← upper_neg (m.point_tail _ h r.horizons)]
  congr 1
  funext z
  exact m.reverse_mean pos p z.1 0 z.2

theorem reverse_lower (pos : X →+ E) {M : ℝ}
    (h : ∀ᵐ ω ∂μ, ∀ x i j, |m.g ω x i j| ≤ M) (r : TailKind) (p : E) :
    m.reverse.siteLower pos r p = -m.siteUpper pos r (-p) := by
  unfold siteUpper siteLower
  rw [← lower_neg (m.point_tail _ h r.horizons)]
  congr 1
  funext z
  exact m.reverse_mean pos p z.1 0 z.2

end
end FiniteRange.Games.TranslateModel
