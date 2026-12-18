import FiniteRange.HJ.TestBounds
import FiniteRange.HJ.DomainRestriction
import Mathlib.Topology.Order.LiminfLimsup

noncomputable section

namespace FiniteRange.HJ

open Filter Set
open scoped Topology

variable {d : ℕ}

/-- Equality on the open domain preserves the subsolution property. -/
theorem subsolution_congr {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u v : SpaceTime d → ℝ} (h : IsSubsolution H D u) (he : Set.EqOn u v D) :
    IsSubsolution H D v := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact UpperSemicontinuousWithinAt.congr_of_eventuallyEq (h.1 z hz) hz
      he.eventuallyEq_nhdsWithin
  · intro z hz φ hφ p r hd hm
    exact h.2 z hz φ hφ p r hd
      (hm.congr (he.symm.eventuallyEq_nhdsWithin.sub (EventuallyEq.refl _ _)) hz)

/-- The maximum of two subsolutions is a subsolution. At an upper
contact at least one branch has the same value and hence the same test. -/
theorem subsolution_max {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {u v : SpaceTime d → ℝ} (hu : IsSubsolution H D u) (hv : IsSubsolution H D v) :
    IsSubsolution H D (fun z => max (u z) (v z)) := by
  refine ⟨hu.1.sup hv.1, ?_⟩
  intro z hz φ hφ p r hd hm
  by_cases huv : v z ≤ u z
  · have he : max (u z) (v z) - φ z = u z - φ z := by rw [max_eq_left huv]
    have hev : (fun y => u y - φ y) ≤ᶠ[𝓝[D] z]
        (fun y => max (u y) (v y) - φ y) :=
      Eventually.of_forall fun y => sub_le_sub_right (le_max_left (u y) (v y)) (φ y)
    have hm' : IsLocalMaxOn (fun y => u y - φ y) D z :=
      Filter.EventuallyLE.isLocalMaxOn hev he hm
    exact hu.2 z hz φ hφ p r hd hm'
  · have he : max (u z) (v z) - φ z = v z - φ z := by rw [max_eq_right (le_of_not_ge huv)]
    have hev : (fun y => v y - φ y) ≤ᶠ[𝓝[D] z]
        (fun y => max (u y) (v y) - φ y) :=
      Eventually.of_forall fun y => sub_le_sub_right (le_max_right (u y) (v y)) (φ y)
    have hm' : IsLocalMaxOn (fun y => v y - φ y) D z :=
      Filter.EventuallyLE.isLocalMaxOn hev he hm
    exact hv.2 z hz φ hφ p r hd hm'

/-- Upper and lower semicontinuous envelopes on an open domain use the
ordinary neighborhood filter within that domain. -/
def upperEnvelope (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  Filter.limsup u (𝓝[D] z)

def lowerEnvelope (D : Set (SpaceTime d)) (u : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  Filter.liminf u (𝓝[D] z)

/-- The upper semicontinuous subsolution competitors of the Perron family. -/
def PerronCandidate (H : Hamiltonian d) (D : Set (SpaceTime d))
    (lo hi v : SpaceTime d → ℝ) : Prop :=
  IsSubsolution H D v ∧ ∀ z ∈ D, lo z ≤ v z ∧ v z ≤ hi z

/-- Supremum of the competitors, point by point. -/
def perronEnvelope (H : Hamiltonian d) (D : Set (SpaceTime d))
    (lo hi : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  sSup {a : ℝ | ∃ v : SpaceTime d → ℝ, PerronCandidate H D lo hi v ∧ v z = a}

/-- X1, the authorized Perron theorem applied to r+H(p,x), in its
upper-semicontinuous competitor form from EXTERNAL.md. The lower and upper
envelopes of the supremum satisfy the opposite viscosity inequalities. -/
def PerronX1 (d : ℕ) : Prop :=
  ∀ (H : Hamiltonian d) (D : Set (SpaceTime d)) (lo hi : SpaceTime d → ℝ),
    IsOpen D → Continuous (Function.uncurry H) →
    ContinuousOn lo D → ContinuousOn hi D →
    IsSubsolution H D lo → IsSupersolution H D hi →
    (∀ z ∈ D, lo z ≤ hi z) →
    IsSubsolution H D (upperEnvelope D (perronEnvelope H D lo hi)) ∧
    IsSupersolution H D (lowerEnvelope D (perronEnvelope H D lo hi))

theorem perron_values_bddAbove {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {lo hi : SpaceTime d → ℝ} {z : SpaceTime d} (hz : z ∈ D) :
    BddAbove {a : ℝ | ∃ v : SpaceTime d → ℝ, PerronCandidate H D lo hi v ∧ v z = a} := by
  refine ⟨hi z, ?_⟩
  rintro a ⟨v, hv, rfl⟩
  exact (hv.2 z hz).2

/-- Every admissible subsolution lies below the pointwise supremum. -/
theorem le_perronEnvelope {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {lo hi v : SpaceTime d → ℝ} (h : PerronCandidate H D lo hi v)
    {z : SpaceTime d} (hz : z ∈ D) :
    v z ≤ perronEnvelope H D lo hi z :=
  le_csSup (perron_values_bddAbove hz) ⟨v, h, rfl⟩

/-- The continuous lower and upper barriers trap the supremum itself. -/
theorem perron_bounds {H : Hamiltonian d} {D : Set (SpaceTime d)}
    {lo hi : SpaceTime d → ℝ} (hsub : IsSubsolution H D lo)
    (hord : ∀ z ∈ D, lo z ≤ hi z) {z : SpaceTime d} (hz : z ∈ D) :
    lo z ≤ perronEnvelope H D lo hi z ∧ perronEnvelope H D lo hi z ≤ hi z := by
  have hlo : PerronCandidate H D lo hi lo :=
    ⟨hsub, fun x hx => ⟨le_rfl, hord x hx⟩⟩
  refine ⟨le_perronEnvelope hlo hz, ?_⟩
  apply csSup_le
  · exact ⟨lo z, lo, hlo, rfl⟩
  · rintro a ⟨v, hv, rfl⟩
    exact (hv.2 z hz).2

/-- For a function bounded between continuous barriers, its upper
semicontinuous envelope lies between its value and the upper barrier.
The inequalities are local, including unbounded initial data. -/
theorem upperEnvelope_bounds {D : Set (SpaceTime d)} {lo hi v : SpaceTime d → ℝ}
    (hlo : ContinuousOn lo D) (hhi : ContinuousOn hi D)
    (h : ∀ z ∈ D, lo z ≤ v z ∧ v z ≤ hi z)
    {z : SpaceTime d} (hz : z ∈ D) :
    v z ≤ upperEnvelope D v z ∧ upperEnvelope D v z ≤ hi z := by
  letI : NeBot (𝓝[D] z) := nhdsWithin_neBot_of_mem hz
  have hvl : ∀ᶠ y in 𝓝[D] z, lo y ≤ v y :=
    (eventually_mem_nhdsWithin (a := z) (s := D)).mono fun y hy => (h y hy).1
  have hvu : ∀ᶠ y in 𝓝[D] z, v y ≤ hi y :=
    (eventually_mem_nhdsWithin (a := z) (s := D)).mono fun y hy => (h y hy).2
  have hl := (hlo z hz).tendsto.isBoundedUnder_ge
  have hu := (hhi z hz).tendsto.isBoundedUnder_le
  obtain ⟨a, ha⟩ := hl
  obtain ⟨b, hb⟩ := hu
  change ∀ᶠ y in 𝓝[D] z, a ≤ lo y at ha
  change ∀ᶠ y in 𝓝[D] z, hi y ≤ b at hb
  have hvl' : (𝓝[D] z).IsBoundedUnder (· ≥ ·) v := by
    refine ⟨a, ?_⟩
    change ∀ᶠ y in 𝓝[D] z, a ≤ v y
    exact (ha.and hvl).mono fun _ hy => hy.1.trans hy.2
  have hvu' : (𝓝[D] z).IsBoundedUnder (· ≤ ·) v := by
    refine ⟨b, ?_⟩
    change ∀ᶠ y in 𝓝[D] z, v y ≤ b
    exact (hvu.and hb).mono fun _ hy => hy.1.trans hy.2
  unfold upperEnvelope
  refine ⟨le_limsup_of_le hvu' (fun c hc => hc.self_of_nhdsWithin hz), ?_⟩
  have hineq := limsup_le_limsup hvu hvl'.isCoboundedUnder_le ⟨b, hb⟩
  rwa [(hhi z hz).tendsto.limsup_eq] at hineq

/-- The first Perron bridge in D2: the upper envelope is itself admissible.
Maximality implies that the supremum is already upper semicontinuous and
a subsolution. The lower envelope is a supersolution by X1. -/
theorem perron_maximal_subsolution (X1 : PerronX1 d)
    {H : Hamiltonian d} {D : Set (SpaceTime d)} {lo hi : SpaceTime d → ℝ}
    (hD : IsOpen D) (hH : Continuous (Function.uncurry H))
    (hlo : ContinuousOn lo D) (hhi : ContinuousOn hi D)
    (hsub : IsSubsolution H D lo) (hsup : IsSupersolution H D hi)
    (hord : ∀ z ∈ D, lo z ≤ hi z) :
    let v := perronEnvelope H D lo hi
    PerronCandidate H D lo hi v ∧ IsSupersolution H D (lowerEnvelope D v) := by
  dsimp only
  let v := perronEnvelope H D lo hi
  have hvb : ∀ z ∈ D, lo z ≤ v z ∧ v z ≤ hi z :=
    fun z hz => perron_bounds hsub hord hz
  obtain ⟨hu, hl⟩ := X1 H D lo hi hD hH hlo hhi hsub hsup hord
  have hub : ∀ z ∈ D, v z ≤ upperEnvelope D v z ∧ upperEnvelope D v z ≤ hi z :=
    fun z hz => upperEnvelope_bounds hlo hhi hvb hz
  have huc : PerronCandidate H D lo hi (upperEnvelope D v) :=
    ⟨hu, fun z hz => ⟨(hvb z hz).1.trans (hub z hz).1, (hub z hz).2⟩⟩
  have he : Set.EqOn (upperEnvelope D v) v D :=
    fun z hz => le_antisymm (le_perronEnvelope huc hz) (hub z hz).1
  exact ⟨⟨subsolution_congr hu he, hvb⟩, hl⟩

end FiniteRange.HJ
