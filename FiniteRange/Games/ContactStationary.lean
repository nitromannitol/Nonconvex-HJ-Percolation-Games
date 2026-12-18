import FiniteRange.Games.ContactShift
import FiniteRange.Games.ContactLaw
import FiniteRange.Games.Stationarity
import FiniteRange.Games.Tilt

/-! H4: contact laws on the Euclidean move lattice and translation of the
event probability under joint stationarity of site vectors. -/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {Ω I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

local instance (priority := 2000) contactStationaryMetric : MetricSpace (Site d) := euclideanMetric d
local instance (priority := 2000) contactStationaryPseudoMetric : PseudoMetricSpace (Site d) := (euclideanMetric d).toPseudoMetricSpace
local instance (priority := 2000) contactStationaryDist : Dist (Site d) := (euclideanMetric d).toPseudoMetricSpace.toDist

theorem lattice_dist_translate (x y z : Site d) : dist (x+z) (y+z) = dist x y := by
  change dist (embed (x+z)) (embed (y+z)) = dist (embed x) (embed y)
  rw [embed_add,embed_add,dist_add_right]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lattice_move_bound (moves : I → J → Site d) {D : ℝ}
    (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D) (x : Site d) (i : I) (j : J) :
    dist (x+moves i j) x ≤ D := by
  change dist (embed (x+moves i j)) (embed x) ≤ D
  rw [move_length]
  exact hD i j

theorem lattice_finite_ball (x : Site d) (R : ℝ) : {y : Site d | dist y x ≤ R}.Finite :=
  latticeBall_finite x R

theorem linearPotential_dist_bound (p q : Space d) (x y : Site d) :
    |linearPotential q x-linearPotential p x-(linearPotential q y-linearPotential p y)| ≤
      ‖q-p‖*dist x y := by
  rw [linearPotential_sub,linearPotential_sub,← map_sub]
  have h := linearPotential_bound (q-p) (x-y)
  rw [show embed (x-y) = embed x-embed y by
    have hh := embed_add (x-y) y
    rw [sub_add_cancel] at hh
    exact eq_sub_of_add_eq hh.symm] at h
  exact h

/-- Measurability in the exact doubled Euclidean ball sigma-field. The
slope restriction is the cone-opening condition of the manuscript H4
construction, ensuring compact height capping is valid. -/
theorem lattice_contact_measurable (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D)
    (p q : Space d) (v c R : ℝ) (hR : 0 ≤ R) (hv : ‖q-p‖ ≤ v) (center : Site d) :
    MeasurableSet[restrictionSigma g {x | dist x center ≤ 2*R}]
      {ω | (latticeGame moves (g ω)).contactEvent rule D
        (linearPotential p) (linearPotential q) v c R center} := by
  classical
  let centers := (lattice_finite_ball center R).toFinset
  let support := (lattice_finite_ball center (2*R)).toFinset
  have hc : ∀ y, y ∈ centers ↔ dist y center ≤ R := fun y => (lattice_finite_ball center R).mem_toFinset
  have hs : ∀ y, y ∈ support ↔ dist y center ≤ 2*R := fun y => (lattice_finite_ball center (2*R)).mem_toFinset
  have hcast : (support:Set (Site d)) = {x | dist x center ≤ 2*R} := by ext x; exact hs x
  rw [← hcast]
  have hv₀ : 0 ≤ v := (norm_nonneg _).trans hv
  refine contactEvent_measurable_restriction (fun x i j => x+moves i j) g rule hD₀
    (lattice_move_bound moves hD) (linearPotential p) (linearPotential q) v c R
    (-(2*v*R)) hR (neg_nonpos.mpr (by positivity)) center centers support hc hs ?_
  intro y hy x hx
  have hb := abs_le.mp (linearPotential_dist_bound p q x y)
  have h₁ := mul_le_mul_of_nonneg_right hv (dist_nonneg (x := x) (y := y))
  have h₂ := mul_le_mul_of_nonneg_left hx hv₀
  constructor <;> linarith

variable [MeasurableSpace Ω]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem restrictionSigma_le_ambient {X : Type*} (g : Ω → PayoffField X I J)
    (hg : Measurable g) (S : Set X) : restrictionSigma g S ≤ ‹MeasurableSpace Ω› := by
  apply iSup_le
  intro x
  exact measurable_iff_comap_le.mp ((measurable_pi_apply (x:X)).comp hg)

theorem lattice_contact_probability_stationary (μ : Measure Ω) (moves : I → J → Site d)
    (g : Ω → PayoffField (Site d) I J) (hg : Measurable g) (hstat : Stationary μ g)
    (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D)
    (p q : Space d) (v c R : ℝ) (hR : 0 ≤ R) (hv : ‖q-p‖ ≤ v) (center : Site d) :
    μ.real {ω | (latticeGame moves (g ω)).contactEvent rule D
        (linearPotential p) (linearPotential q) v c R center} =
    μ.real {ω | (latticeGame moves (g ω)).contactEvent rule D
        (linearPotential p) (linearPotential q) v c R 0} := by
  let E : Set (PayoffField (Site d) I J) := {f |
    (latticeGame moves f).contactEvent rule D (linearPotential p) (linearPotential q) v c R 0}
  have hm : MeasurableSet E :=
    (restrictionSigma_le_ambient id measurable_id {x | dist x 0 ≤ 2*R}) _
      (lattice_contact_measurable moves id rule hD₀ hD p q v c R hR hv 0)
  have htrans : (fun ω x => g ω (x+center)) ⁻¹' E =
      {ω | (latticeGame moves (g ω)).contactEvent rule D
        (linearPotential p) (linearPotential q) v c R center} := by
    ext ω
    simpa only [E,Set.mem_preimage,Set.mem_setOf_eq,zero_add] using
      contactEvent_translate moves (g ω) lattice_dist_translate rule D
        (linearPotential p) (linearPotential q) v c R 0 center
  have hg' : Measurable (fun ω x => g ω (x+center)) :=
    measurable_pi_iff.mpr (fun x => (measurable_pi_apply (x+center)).comp hg)
  rw [← htrans,measureReal_def,← Measure.map_apply hg' hm,hstat center,
    Measure.map_apply hg hm,← measureReal_def]
  rfl

end
end FiniteRange.Games
