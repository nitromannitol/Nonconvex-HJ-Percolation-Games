import FiniteRange.Shared.SpaceTime
import FiniteRange.Shared.StrongLevels

/-! HJ A1. Passing from one-site tail thresholds to simultaneous estimates
for later times, spatial balls with polynomially growing radii, and compact
sets of slopes. The stationarity used here is only at single slopes. -/
open MeasureTheory Filter Set Real
namespace FiniteRange.Shared

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l d : ℕ} {β ν : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem later_fixed (hl : l ≠ 0) (hβ : 0 ≤ β) (hν : 0 ≤ ν)
    (X : ℝ → V → Ω → ℝ) {a b C : ℝ} (hab : a < b) (hC : 0 ≤ C)
    (hf : LogTail l (fun t => μ.real {ω | a < X t 0 ω}))
    (hs : ∀ t > 0, ∀ x, μ.real {ω | a < X t x ω} = μ.real {ω | a < X t 0 ω})
    (hm : ∀ t > 0, ∀ u ∈ Icc t (2*t), ∀ x y ω,
      X u x ω - X t y ω ≤ C * (dist x y + u - t) / t) :
    LogTail l (fun t => μ.real {ω | ∃ u ≥ t, ∃ x : V, ‖x‖ ≤ β*u^ν ∧ b < X u x ω}) := by
  refine spacetime_later hl hβ hν (fun t x => {ω | b < X t x ω})
    (fun t x => {ω | a < X t x ω}) hf hs ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_ge_atTop (C*(d+2 : ℝ)/(b-a)+1)] with t ht ht' u hu x y hxy ω hω
  have hfloor := Nat.lt_floor_add_one u
  have hpos : 0 < (⌊u⌋₊ : ℝ) := by linarith [hu.1]
  have hu' : u ∈ Icc (⌊u⌋₊ : ℝ) (2*⌊u⌋₊) :=
    ⟨Nat.floor_le (by linarith [hu.1]), by linarith [hu.1]⟩
  have hc : C * ((d:ℝ)+2) ≤ (⌊u⌋₊ : ℝ) * (b-a) :=
    (div_le_iff₀ (sub_pos.mpr hab)).mp (by linarith [hu.1])
  have he : C * (dist x y + u - ⌊u⌋₊) / (⌊u⌋₊ : ℝ) ≤ b-a := by
    rw [div_le_iff₀ hpos, mul_comm (b-a)]
    exact (mul_le_mul_of_nonneg_left (by linarith : dist x y + u - ⌊u⌋₊ ≤ (d:ℝ)+2) hC).trans hc
  change b < X u x ω at hω
  change a < X ⌊u⌋₊ y ω
  linarith [(hm _ hpos _ hu' x y ω).trans he]

variable {P : Type*} [PseudoMetricSpace P] [CompactSpace P]

theorem later_compact (hl : l ≠ 0) (hβ : 0 ≤ β) (hν : 0 ≤ ν)
    (X : P → ℝ → V → Ω → ℝ) {C M : ℝ} (hC : 0 ≤ C)
    (hs : ∀ p t, 0 < t → ∀ x a, μ.real {ω | a < X p t x ω} = μ.real {ω | a < X p t 0 ω})
    (hm : ∀ p t, 0 < t → ∀ u ∈ Icc t (2*t), ∀ x y ω,
      X p u x ω - X p t y ω ≤ C * (dist x y + u - t) / t)
    (hL : ∀ t > 0, ∀ x ω p q, X p t x ω ≤ X q t x ω + M * dist p q)
    {f : P → ℝ} (hf : Continuous f)
    (hp : ∀ p, ∃ a < f p, LogTail l (fun t => μ.real {ω | a < X p t 0 ω})) :
    LogTail l (fun t => μ.real {ω | ∃ u ≥ t, ∃ x : V,
      ‖x‖ ≤ β*u^ν ∧ ∃ p, f p < X p u x ω}) := by
  choose a ha ht using hp
  choose b hb hb' using fun p => exists_between (ha p)
  let U := fun q => {p | b q + M * dist p q < f p}
  have ho : ∀ q, IsOpen (U q) := fun _ => isOpen_lt
    (continuous_const.add (continuous_const.mul (continuous_id.dist continuous_const))) hf
  have hc : univ ⊆ ⋃ q, U q := fun p _ => mem_iUnion.mpr ⟨p, by simpa [U] using hb' p⟩
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover U ho hc
  let B := fun q t => {ω | ∃ u ≥ t, ∃ x : V, ‖x‖ ≤ β*u^ν ∧ b q < X q u x ω}
  have hr : ∀ q, LogTail l (fun t => μ.real (B q t)) := fun q =>
    later_fixed hl hβ hν (X q) (hb q) hC (ht q) (fun t ht x => hs q t ht x _) (hm q)
  refine (LogTail.finite_sum hl s _ (fun q _ => hr q)).mono ?_
  filter_upwards [eventually_gt_atTop 0] with t ht0
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _))
    (measureReal_biUnion_finset_le s (fun q => B q t))
  rintro ω ⟨u,hu,x,hx,p,hp⟩
  obtain ⟨q,hq,hpq⟩ := mem_iUnion₂.mp (hcov (mem_univ p))
  change b q + M * dist p q < f p at hpq
  exact mem_iUnion₂.mpr ⟨q,hq,u,hu,x,hx,by linarith [hL u (ht0.trans_le hu) x ω p q]⟩

end FiniteRange.Shared
