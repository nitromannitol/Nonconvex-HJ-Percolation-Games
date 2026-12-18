import FiniteRange.Shared.PlaneTests

/-! Simultaneous subsequences for arbitrary prescribed sequences, common to
every start, announcement rule, and both evaluations in dimension d+2. -/
open Filter MeasureTheory Set
open scoped ENNReal
namespace FiniteRange.Games.Counterexample
open FiniteRange.Shared

theorem lift_endpoint (p : unitInterval) (d : ℕ)
    (ν : ℕ → ℕ) (hν : Tendsto ν atTop atTop) (a : ℝ)
    (h : ∀ k : ℕ, ∃ (S : ℕ → Finset (PlaneSite × Bool))
      (E : ℕ → Set (BondField PlaneSite)) (u : ℝ≥0∞), u ≠ 0 ∧
      (∀ z, ∀ᶠ n in atTop, z ∉ S n) ∧ ∀ᶠ n in atTop,
        ReadsOnly (E n) (S n) ∧ u ≤ bondLaw PlaneSite p (E n) ∧
        ∀ ω ∈ E n, ∀ z, |transverse z| ≤ k → |height z| ≤ k → ∀ rule e,
          |evaluate (game upward ω) rule n z e - a| ≤ errorRate k) :
    ∀ᵐ ω ∂bondLaw (Site (d+2)) p, CommonLimit (game (planeJump d) ω) ν a := by
  classical
  obtain ⟨code,hinj⟩ := exists_injective_nat (Fin d → ℤ)
  let size := fun x : Site (d+2) => max (code (extraPart x))
    (max (transverse (planePart x)).natAbs (height (planePart x)).natAbs)
  apply common_from_tests p _ ν hν size
  intro k
  obtain ⟨S,E,u,hu,hs,he⟩ := h k
  have hfin := (finite_Iic k).preimage (hinj.injOn (s := code ⁻¹' Iic k))
  let s := hfin.toFinset
  refine ⟨fun n => sitesUsed s (S n),fun n => allPlanes s (E n),u^s.card,
    pow_ne_zero _ hu,sitesUsed_escape s S hs,?_⟩
  filter_upwards [he] with n hn
  refine ⟨allPlanes_depends s hn.1,?_,?_⟩
  · rw [allPlanes_law p s hn.1]
    exact pow_le_pow_left₀ zero_le hn.2.1 _
  intro ω hω x hx rule e
  obtain ⟨hz,hx'⟩ := max_le_iff.mp hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hx'
  have hmem : extraPart x ∈ s := hfin.mem_toFinset.mpr hz
  have ht := mem_iInter₂.mp hω (extraPart x) hmem
  rw [plane_eval]
  exact hn.2.2 _ ht (planePart x) (by rw [← Int.natCast_natAbs]; exact_mod_cast h₁) (by rw [← Int.natCast_natAbs]; exact_mod_cast h₂) rule e

end FiniteRange.Games.Counterexample
