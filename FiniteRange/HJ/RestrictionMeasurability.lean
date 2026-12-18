import FiniteRange.HJ.RandomField
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

noncomputable section

namespace FiniteRange.HJ

open Set MeasureTheory TopologicalSpace
open scoped Topology

variable {K Ω : Type*} [MetricSpace K] [CompactSpace K] [SecondCountableTopology K]
  [MeasurableSpace Ω]

/-- Countably many evaluations of continuous functions on a compact metric
space determine their sup distance to any fixed continuous function.
Consequently that distance is measurable under the evaluation sigma-field. -/
theorem measurable_restriction_dist (F : Ω → C(K, ℝ))
    (hF : ∀ x : K, Measurable (fun ω => F ω x)) (c : C(K, ℝ)) :
    Measurable (fun ω => dist (F ω) c) := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense K
  letI : Countable s := countable_coe_iff.mpr hsc
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · have he : (fun ω => dist (F ω) c) ⁻¹' Iic r =
        ⋂ x : s, {ω | dist (F ω x) (c x) ≤ r} := by
      ext ω
      constructor
      · intro h
        exact mem_iInter.mpr fun x => (ContinuousMap.dist_le hr).mp h x
      · intro h
        apply (ContinuousMap.dist_le hr).mpr
        intro x
        have hclosed : IsClosed {z : K | dist (F ω z) (c z) ≤ r} :=
          isClosed_le ((F ω).continuous.dist c.continuous) continuous_const
        have hsubset : s ⊆ {z : K | dist (F ω z) (c z) ≤ r} := by
          intro z hz
          exact mem_iInter.mp h ⟨z,hz⟩
        exact closure_minimal hsubset hclosed (hsd x)
    rw [he]
    exact MeasurableSet.iInter fun x =>
      measurableSet_le ((hF x).dist measurable_const) measurable_const
  · have he : (fun ω => dist (F ω) c) ⁻¹' Iic r = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      exact fun h => hr (dist_nonneg.trans h)
    rw [he]
    exact MeasurableSet.empty

/-- A real functional that is Lipschitz in the restricted continuous field
is measurable. Use a countable dense family in the image rather than
assuming a measurable selection or a Borel projection theorem. -/
theorem measurable_restriction_functional (F : Ω → C(K, ℝ))
    (hF : ∀ x : K, Measurable (fun ω => F ω x))
    (G : Ω → ℝ)
    (hG : ∀ ω ω', |G ω-G ω'| ≤ dist (F ω) (F ω')) :
    Measurable G := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense (Set.range F)
  letI : Countable s := countable_coe_iff.mpr hsc
  choose rep hrep using fun i : s => i.val.property
  apply measurable_of_Iio
  intro a
  have he : G ⁻¹' Iio a =
      ⋃ i : s, {ω | G (rep i) + dist (F ω) (F (rep i)) < a} := by
    ext ω
    constructor
    · intro h
      have hlt : G ω < a := h
      let δ := (a-G ω)/3
      have hδ : 0 < δ := by dsimp [δ]; linarith
      let f : Set.range F := ⟨F ω, ω, rfl⟩
      obtain ⟨i, hi, hdist⟩ := hsd.exists_dist_lt f hδ
      have hd : dist (F ω) (F (rep ⟨i,hi⟩)) < δ := by
        rw [hrep]
        exact hdist
      have hg := (abs_le.mp (hG ω (rep ⟨i,hi⟩))).1
      apply mem_iUnion.mpr
      refine ⟨⟨i,hi⟩, ?_⟩
      change G (rep ⟨i,hi⟩) + dist (F ω) (F (rep ⟨i,hi⟩)) < a
      dsimp [δ] at hd
      linarith
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      have hg := (abs_le.mp (hG ω (rep i))).2
      change G (rep i) + dist (F ω) (F (rep i)) < a at hi
      change G ω < a
      linarith
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    measurableSet_lt (measurable_const.add (measurable_restriction_dist F hF (F (rep i))))
      measurable_const

/-- Relative closed subsets of the range of compact-field restrictions are
measurable in the evaluation sigma-field. Distance to a nonempty closed
subset is a 1-Lipschitz functional, so no general projection/selection
theorem is invoked. -/
theorem measurable_restriction_closed_event (F : Ω → C(K, ℝ))
    (hF : ∀ x : K, Measurable (fun ω => F ω x))
    {A : Set (Set.range F)} (hA : IsClosed A) :
    MeasurableSet {ω | (⟨F ω, ω, rfl⟩ : Set.range F) ∈ A} := by
  by_cases hne : A.Nonempty
  · let G : Ω → ℝ := fun ω => Metric.infDist (⟨F ω, ω, rfl⟩ : Set.range F) A
    have hG : ∀ ω ω', |G ω-G ω'| ≤ dist (F ω) (F ω') := by
      intro ω ω'
      have hh := (Metric.lipschitz_infDist_pt A).dist_le_mul
        (⟨F ω,ω,rfl⟩ : Set.range F) (⟨F ω',ω',rfl⟩ : Set.range F)
      change dist (G ω) (G ω') ≤ (1 : ℝ) * dist (F ω) (F ω') at hh
      simpa [Real.dist_eq] using hh
    have hm := measurable_restriction_functional F hF G hG
    have he : {ω | (⟨F ω, ω, rfl⟩ : Set.range F) ∈ A} = G ⁻¹' ({0} : Set ℝ) := by
      ext ω
      exact hA.mem_iff_infDist_zero hne
    rw [he]
    exact hm (measurableSet_singleton _)
  · have he : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [he]

end FiniteRange.HJ
