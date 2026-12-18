import FiniteRange.Shared.PlaneBarrier

/-! D8 and A1. Bounds at a single realization and at both strict
probability thresholds, including the global upper bound by reflection. -/
open MeasureTheory
namespace FiniteRange.HJ
open FiniteRange.Shared
variable {Ω : Type*} {d : ℕ} {H : Ω → Hamiltonian d} {S : Ω → Evolution d}

theorem plane_lower_estimate (h : UniformRegularity H) (hs : ∀ ω, SolvesCauchy (H ω) (S ω))
    (p : Space d) (a : ℝ) (ha : ∀ ω x, a ≤ H ω p x)
    (t : ℝ) (ht : 0 < t) (ω : Ω) (x : Space d) :
    a ≤ affineDecrease (S ω) t x p := by
  have hh := plane_upper h.modulus hs p a ha t ht ω x
  rw [affineDecrease,decrease,le_div_iff₀ ht]
  linarith

theorem plane_range (h : UniformRegularity H) (hs : ∀ ω, SolvesCauchy (H ω) (S ω))
    (p : Space d) {a b : ℝ} (ha : ∀ ω x, a ≤ H ω p x) (hb : ∀ ω x, H ω p x ≤ b)
    (t : ℝ) (ht : 0 < t) (ω : Ω) (x : Space d) :
    a ≤ affineDecrease (S ω) t x p ∧ affineDecrease (S ω) t x p ≤ b := by
  refine ⟨plane_lower_estimate h hs p a ha t ht ω x,?_⟩
  have hh := plane_lower_estimate (reflect_regular h) (fun i => reflectedEvolution_solves (hs i))
    (-p) (-b) (fun i y => by simpa [reflectedHamiltonian] using neg_le_neg (hb i y)) t ht ω x
  rwa [reflected_affineDecrease,neg_neg,neg_le_neg_iff] at hh

theorem realized_plane_range (h : UniformRegularity H) (hs : ∀ ω, SolvesCauchy (H ω) (S ω))
    (ω : Ω) (p : Space d) {a b : ℝ} (ha : ∀ x, a ≤ H ω p x) (hb : ∀ x, H ω p x ≤ b)
    (t : ℝ) (ht : 0 < t) (x : Space d) :
    a ≤ affineDecrease (S ω) t x p ∧ affineDecrease (S ω) t x p ≤ b := by
  have hr : UniformRegularity (fun _ : Unit => H ω) := by
    intro P hP
    obtain ⟨C,hC,θ,hp,hx⟩ := h P hP
    exact ⟨C,hC,θ,fun _ => hp ω,fun _ => hx ω⟩
  exact plane_range hr (fun _ => hs ω) p (fun _ => ha) (fun _ => hb) t ht () x

theorem threshold_range [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {l : ℕ}
    (h : UniformRegularity H) (hs : ∀ ω, SolvesCauchy (H ω) (S ω)) (hl : l ≠ 0)
    (p : Space d) {a b : ℝ} (ha : ∀ ω x, a ≤ H ω p x) (hb : ∀ ω x, H ω p x ≤ b) :
    a ≤ levelV μ hl (affineField S) p ∧
      levelV μ hl (affineField S) p ≤ levelU μ hl (affineField S) p ∧
      levelU μ hl (affineField S) p ≤ b :=
  level_range hl p (fun t ht ω => plane_range h hs p ha hb t ht ω 0)

end FiniteRange.HJ
