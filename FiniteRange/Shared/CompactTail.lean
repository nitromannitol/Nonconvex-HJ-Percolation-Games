import FiniteRange.Shared.Threshold
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Order.Filter.Finite

/-! Reflection and simultaneous bounds on compact slope sets.
A compact subset may be used as the index type, so the comparison function need
only be continuous on that subset. -/
open Filter Set
namespace FiniteRange.Shared
variable {α : Type*} {F : Filter α} {X : α → ℝ}

theorem TailBound.neg (h : TailBound F X) : TailBound F (fun i => -X i) := by
  obtain ⟨a,ha⟩ := h.below
  obtain ⟨b,hb⟩ := h.above
  exact ⟨⟨-b,hb.mono fun _ hi => neg_le_neg hi⟩, ⟨-a,ha.mono fun _ hi => neg_le_neg hi⟩⟩

theorem upper_neg [F.NeBot] (h : TailBound F X) :
    upper F (fun i => -X i) = -lower F X := by
  apply le_antisymm
  · by_contra! he
    obtain ⟨a,ha,hb⟩ := exists_between he
    have hi := h.lower_eventually (show -a < lower F X by linarith)
    exact hb.not_ge (h.neg.upper_le (hi.mono fun _ hx => neg_le.mp hx))
  · by_contra! he
    obtain ⟨a,ha,hb⟩ := exists_between he
    have hi := h.neg.upper_eventually ha
    have := h.le_lower (a := -a) (hi.mono fun _ hx => neg_le.mp hx)
    linarith

theorem lower_neg [F.NeBot] (h : TailBound F X) :
    lower F (fun i => -X i) = -upper F X := by
  simpa using congrArg Neg.neg (upper_neg h.neg).symm

variable {P : Type*} [PseudoMetricSpace P] [CompactSpace P] {Y : P → α → ℝ}
    {f : P → ℝ} {M : ℝ}

/-- Finite subcover at intermediate levels. -/
theorem compact_upper (hY : ∀ p, TailBound F (Y p)) (hf : Continuous f)
    (gap : ∀ p, upper F (Y p) < f p)
    (lip : ∀ᶠ i in F, ∀ p q, Y p i ≤ Y q i + M * dist p q) :
    ∀ᶠ i in F, ∀ p, Y p i < f p := by
  choose a h₁ h₂ using fun p => exists_between (gap p)
  let U := fun q => {p | a q + M * dist p q < f p}
  have ho : ∀ q, IsOpen (U q) := fun _ => isOpen_lt
    (continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))) hf
  have hc : univ ⊆ ⋃ q, U q := fun p _ => mem_iUnion.mpr ⟨p, by simpa [U] using h₂ p⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have ha : ∀ᶠ i in F, ∀ q ∈ s, Y q i ≤ a q :=
    (eventually_all_finset s).mpr fun q _ => (hY q).upper_eventually (h₁ q)
  filter_upwards [ha,lip] with i hi hl p
  obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact (hl p q).trans_lt ((add_le_add_left (hi q hq) _).trans_lt hpq)

theorem compact_lower [F.NeBot] (hY : ∀ p, TailBound F (Y p)) (hf : Continuous f)
    (gap : ∀ p, f p < lower F (Y p))
    (lip : ∀ᶠ i in F, ∀ p q, Y p i ≤ Y q i + M * dist p q) :
    ∀ᶠ i in F, ∀ p, f p < Y p i := by
  have g : ∀ p, upper F (fun i => -Y p i) < -f p := by
    intro p
    rw [upper_neg (hY p)]
    exact neg_lt_neg (gap p)
  have hl : ∀ᶠ i in F, ∀ p q, -Y p i ≤ -Y q i + M * dist p q := by
    filter_upwards [lip] with i hi p q
    rw [dist_comm]
    linarith [hi q p]
  exact (compact_upper (fun p => (hY p).neg) hf.neg g hl).mono
    (fun _ hi p => neg_lt_neg_iff.mp (hi p))

end FiniteRange.Shared
