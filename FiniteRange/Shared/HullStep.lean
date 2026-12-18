import FiniteRange.Shared.Hull
import FiniteRange.Shared.ContactThreshold

/-! HJ G5. Iterating the local plane test on successively narrower annuli.
The multiplication form of the bounds avoids dividing by the dyadic scale. -/
open Metric Set
namespace FiniteRange.HJ
open FiniteRange.Shared

variable {d n : ℕ} {p y z : Space d} {q : ℕ → Space d} {L : Set (Space d)}
  {δ M P b c r J α : ℝ} {S : Evolution d} {w : Space d → ℝ}

def Band (r J : ℝ) (i : ℕ) (z : Space d) :=
  2^i * r ≤ J*‖z‖ ∧ 2^i * ‖z‖ ≤ J*r

theorem Band.mono {i j : ℕ} (h : Band r J j z) (hr : 0 < r) (hij : i ≤ j) :
    Band r J i z :=
  ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) hr.le).trans h.1,
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hij) (norm_nonneg _)).trans h.2⟩

theorem Band.expand {i : ℕ} (h : Band r J (i+1) z) (hJ : 0 < J)
    {v : Space d} (hv : ‖v‖ ≤ ‖z‖/8) : Band r J i (z+v) := by
  have hlo : ‖z‖ ≤ 2*‖z+v‖ := by
    have hh := norm_sub_le (z+v) v
    rw [add_sub_cancel_right] at hh
    linarith [norm_nonneg z]
  have hhi : ‖z+v‖ ≤ 2*‖z‖ := by linarith [norm_add_le z v,norm_nonneg z]
  obtain ⟨h₁,h₂⟩ := h
  rw [pow_succ] at h₁ h₂
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left hlo hJ.le]
  linarith only [h₂,mul_le_mul_of_nonneg_left hhi (show (0:ℝ) ≤ 2^i by positivity)]

theorem hull_step (hr : 0 < r) (hJ : 0 < J) (hM : 1 ≤ M)
    (hα : α = 1/(8*M)) (hδ : 0 < δ) (hgap : 4*δ ≤ α*(c-b)/2)
    (hq : ∀ i ≤ n, ‖q i‖ ≤ P) (hs : SlopeList L p δ P q n)
    (hw : SpatialLipschitz P w) (hbase : ∀ z, plane p z ≤ w (y+z))
    (ha : AddsConstants S) (hloc : LocalOrder S P M)
    (hstep : ∀ z, ‖z‖ ≤ J*r → 0 < ‖z‖ →
      S (α*‖z‖) w (y+z) ≤ w (y+z) - c*(α*‖z‖))
    (hgood : ∀ i ≤ n, ∀ z : Space d, r/J ≤ ‖z‖ → ‖z‖ ≤ J*r →
      affineDecrease S (α*‖z‖) (y+z) (q i) ≤ (b+c)/2) :
    ∀ i ≤ n, ∀ z, Band r J (i+1) z → plane (q i) z + 4*δ*‖z‖ ≤ w (y+z) := by
  have hm := zero_lt_one.trans_le hM
  have hα' : 0 < α := hα.symm ▸ (by positivity : (0:ℝ) < 1/(8*M))
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi z hz
    obtain ⟨hz₁,hz₂⟩ := hz.mono hr (Nat.zero_le _)
    rw [pow_zero,one_mul,mul_comm J] at hz₁
    rw [pow_zero,one_mul] at hz₂
    have hlo := (div_le_iff₀ hJ).mpr hz₁
    have hz0 := (div_pos hr hJ).trans_le hlo
    obtain ⟨v,hv,hv'⟩ := contact_plane_test hm.le (mul_pos hα' hz0) ha hloc hw
      (y+z) (q i) (hq i hi) (hstep z hz₂ hz0)
    rw [hα,← mul_assoc,show M*(1/(8*M)) = 1/8 by field_simp] at hv
    have hband := hz.expand hJ (v := v) (by linarith)
    have hprev : plane (q i) (z+v) ≤ w (y+(z+v)) := by
      cases i with
      | zero => rw [hs.start]; exact hbase _
      | succ j =>
        apply hs.next_margin hδ hi
        intro m hm'
        exact ih m (by omega) (by omega) _ (hband.mono hr (by omega))
    rw [show plane (q i) (z+v) = plane (q i) z + plane (q i) v by
      simp only [plane,inner_add_right]] at hprev
    rw [add_assoc] at hv'
    linarith only [hprev,hv',mul_le_mul_of_nonneg_right hgap hz0.le,
      mul_le_mul_of_nonneg_left (hgood i hi z hlo hz₂) (mul_pos hα' hz0).le]

end FiniteRange.HJ
