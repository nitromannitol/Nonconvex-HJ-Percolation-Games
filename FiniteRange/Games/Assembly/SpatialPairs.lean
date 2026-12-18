import FiniteRange.Games.SpatialEndpoints
import FiniteRange.Shared.TrialEvents

/-! C7. At every sufficiently large scale, both endpoints occur up to any
specified error, in every linearly growing ball, with the same two witnesses
for both evaluations and all three rules. -/
open MeasureTheory Filter Topology
namespace FiniteRange.Games.Counterexample

variable {p : unitInterval} {w : ℕ → ℕ}

def NearEndpoint {Z I J : Type*} [AddCommGroup Z] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] (G : Game Z I J) (n : ℕ) (a ε : ℝ) (z : Z) :=
  ∀ rule e, |evaluate G rule n z e - a| ≤ ε

theorem eval_shift (ω : BondField PlaneSite) (z : PlaneSite) {n : ℕ} (hn : 0 < n)
    (rule : Rule) (e : Bool) :
    evaluate (game upward ω) rule n z e =
      evaluate (game upward (shiftBond z ω)) rule n 0 e := by
  cases e with
  | false => simp only [evaluate,Game.average,Game.total,game_shift_evaluation,zero_add]
  | true =>
    rw [evaluate,evaluate,game_shift_discount _ _ _ (by positivity) (rate_le_one hn),zero_add]

def Found (ω : BondField PlaneSite) (n : ℕ) (r ε a : ℝ) :=
  ∃ z : PlaneSite, z.2 = 0 ∧ 0 ≤ z.1 ∧ (z.1:ℝ) ≤ r*n ∧ NearEndpoint (game upward ω) n a ε z

theorem spatial_errors (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂bondLaw PlaneSite p, ∀ᶠ n : ℕ in atTop,
      Found ω n r (errorRate k) 1 ∧ Found ω n r (errorRate k) (1/2) := by
  let l := k+3
  have hl : 2 < l := by unfold l; omega
  have hl' : 0 < l := by omega
  have hm := evenScale_tendsto hl'
  have he (n : ℕ) : Even (evenScale l n : ℤ) := by
    simp only [evenScale,Nat.cast_mul,Nat.cast_ofNat]
    exact even_two_mul _
  have hb (n : ℕ) : evenScale l n ≤ n :=
    (Nat.le_mul_of_pos_left _ hl').trans (evenScale_bounds hl' n).1
  have h := spatial_long_short_success p w _ h₁₀ h₁₂ h₁₃ hm hb he
    (show 2 < l^2 by nlinarith) hr
  have ht := (stripOffset_tendsto h₁₀.width_tendsto).comp hm
  filter_upwards [h] with ω hω
  filter_upwards [hω,evenScale_trials hl 0,ht.eventually (eventually_gt_atTop ((0:ℤ)+1))]
    with n h₀ hs ha
  have hv (z : PlaneSite) (rule : Rule) (e : Bool) :=
    errors_on_tests (ω := shiftBond z ω) (W := ↑(roundedWidth (w (evenScale l n))))
      (z := 0) hl hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 ha (Int.natCast_nonneg _)
      (by simp [transverse]) (by simp [height]) rule e
  obtain ⟨⟨x,hx,hx',hx'',hx₁⟩,⟨y,hy,hy',hy'',hy₁⟩⟩ := h₀
  refine ⟨⟨x,hx,hx',hx'',?_⟩,⟨y,hy,hy',hy'',?_⟩⟩
  · intro rule e
    rw [eval_shift _ _ hs.2.1]
    exact (hv x rule e).1 hx₁
  intro rule e
  rw [eval_shift _ _ hs.2.1]
  exact (hv y rule e).2 hy₁

theorem spatial_pairs (h₁₀ : X10CriticalRectangles p w) (h₁₂ : X12CrossingUpper p w)
    (h₁₃ : X13SublinearWidth w) :
    ∀ᵐ ω ∂bondLaw PlaneSite p, ∀ r > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      Found ω n r ε 1 ∧ Found ω n r ε (1/2) := by
  have h (k : ℕ) := spatial_errors h₁₀ h₁₂ h₁₃ k
    (show 0 < errorRate k by unfold errorRate; positivity)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  intro r hr ε hε
  obtain ⟨k,hk⟩ := (errorRate_zero.eventually (gt_mem_nhds (lt_min hr hε))).exists
  obtain ⟨hkr,hke⟩ := lt_min_iff.mp hk
  filter_upwards [hω k] with n hn
  have transfer (a : ℝ) (hf : Found ω n (errorRate k) (errorRate k) a) : Found ω n r ε a := by
    obtain ⟨z,hz,hz',hb,ht⟩ := hf
    exact ⟨z,hz,hz',hb.trans (mul_le_mul_of_nonneg_right hkr.le (by positivity)),
      fun rule e => (ht rule e).trans hke.le⟩
  exact ⟨transfer _ hn.1,transfer _ hn.2⟩

end FiniteRange.Games.Counterexample
