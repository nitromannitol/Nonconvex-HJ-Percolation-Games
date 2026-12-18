import FiniteRange.Shared.CommonSubsequences
import FiniteRange.Games.Planes

/-! Games C5/C6. Combining the same finite test on finitely many distinct
planes costs a fixed power of its probability. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace FiniteRange.Games.Counterexample
open FiniteRange.Shared

variable {d : ℕ} {S : Finset (PlaneSite × Bool)} {E : Set (BondField PlaneSite)}

def allPlanes (s : Finset (Fin d → ℤ)) (E : Set (BondField PlaneSite)) :=
  ⋂ z ∈ s, planeRestriction d z ⁻¹' E

theorem allPlanes_law (p : unitInterval) (s : Finset (Fin d → ℤ)) (he : ReadsOnly E S) :
    bondLaw (Site (d+2)) p (allPlanes s E) = (bondLaw PlaneSite p E) ^ s.card := by
  let A := fun z => planeRestriction d z ⁻¹' E
  have hA (z) : MeasurableSet (A z) :=
    finiteSupport_measurable _ (liftedSupport_readsOnly d z he)
  have hi : iIndepSet A (bondLaw (Site (d+2)) p) := by
    refine independent_cylinders (individualBond_independent _ p)
      (fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
      (fun z => liftedSupport d z S) A ?_ ?_
    · exact fun z ω ω' hh => (liftedSupport_readsOnly d z he ω ω' hh).mp
    exact fun _ _ h => liftedSupport_disjoint d h S S
  have heq (z) : bondLaw (Site (d+2)) p (A z) = bondLaw PlaneSite p E := by
    rw [← planeRestriction_law d z p,Measure.map_apply _ (finiteSupport_measurable _ he)]
    exact measurable_pi_lambda _ fun w => measurable_pi_apply (joinPlane d w z)
  refine ((iIndepSet_iff_meas_biInter hA).mp hi s).trans ?_
  simp only [heq,Finset.prod_const]

def sitesUsed (s : Finset (Fin d → ℤ)) (S : Finset (PlaneSite × Bool)) :=
  (s.biUnion fun z => liftedSupport d z S).image Prod.fst

theorem sitesUsed_escape (s : Finset (Fin d → ℤ)) (T : ℕ → Finset (PlaneSite × Bool))
    (h : ∀ a, ∀ᶠ n in atTop, a ∉ T n) (x : Site (d+2)) :
    ∀ᶠ n in atTop, x ∉ sitesUsed s (T n) := by
  filter_upwards [liftedSupport_escape d T h (x,true),
    liftedSupport_escape d T h (x,false)] with n ht hf hx
  obtain ⟨⟨y,i⟩,hy,hx'⟩ := Finset.mem_image.mp hx
  change y = x at hx'
  subst y
  obtain ⟨z,_,hz⟩ := Finset.mem_biUnion.mp hy
  cases i
  · exact hf z hz
  exact ht z hz

theorem allPlanes_depends (s : Finset (Fin d → ℤ)) (he : ReadsOnly E S) :
    Depends (fun z (ω : BondField (Site (d+2))) => ω z) (sitesUsed s S) (allPlanes s E) := by
  intro ω ω' hh hω
  simp only [allPlanes,mem_iInter] at hω ⊢
  intro z hz
  refine (liftedSupport_readsOnly d z he ω ω' ?_).mp (hω z hz)
  intro i hi
  exact congrFun (hh i.1 (Finset.mem_image.mpr
    ⟨i,Finset.mem_biUnion.mpr ⟨z,hz,hi⟩,rfl⟩)) i.2

theorem plane_eval (d : ℕ) (ω : BondField (Site (d+2))) (x : Site (d+2))
    (rule : Rule) (n : ℕ) (e : Bool) :
    evaluate (game (planeJump d) ω) rule n x e =
    evaluate (game upward (planeRestriction d (extraPart x) ω)) rule n (planePart x) e := by
  cases e with
  | false =>
    rw [evaluate,evaluate,Game.average,Game.average,Game.total,Game.total,
      ← plane_evaluation,joinPlane_split]
  | true => rw [evaluate,evaluate,← plane_discount,joinPlane_split]

end FiniteRange.Games.Counterexample
