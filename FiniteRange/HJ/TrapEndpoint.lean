import FiniteRange.HJ.TrapApplication
import FiniteRange.HJ.TrapProbability
import FiniteRange.HJ.TrapLimits
import FiniteRange.HJ.ScaledSolution

noncomputable section

namespace FiniteRange.HJ

open Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One probability-one good-geometry event works for every spatial center
in the expanding observation balls. -/
theorem trap_geometry_ae (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
      ∀ x : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m →
        ∃ z ∈ Q.points ω m, ‖x-z‖ ≤ trapDistance m ∧
          ∀ j > m, ∀ w ∈ Q.points ω j, (m:ℝ)*trapTime m+1 ≤ ‖w-x‖ := by
  classical
  let s : ℕ → Finset (Space d) := fun m =>
    if hm : 2 ≤ m then Classical.choose (trapCover_exists d m hm) else ∅
  have hs : ∀ m ≥ 2, TrapCover d m (s m) := by
    intro m hm
    simpa [s,hm] using Classical.choose_spec (trapCover_exists d m hm)
  obtain ⟨a,C,ha,hC,hprob⟩ := trap_bad_probability hd Q s hs
  filter_upwards [trap_eventually_good μ hd ha hC (fun m => trapBadEvent Q.points m (s m)) hprob]
    with ω hgood
  filter_upwards [hgood,eventually_ge_atTop 2] with m hm hm2
  exact ⟨hm2,trap_good_geometry hm2 (hs m hm2) hm⟩

/-- The exact C2 bound on the single good-geometry event, simultaneously
for every Lipschitz initial datum and every center and horizon in the
expanding cylinder. -/
theorem trap_uniform_error_ae (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d)) (K : TrapKernel d)
    (S : Ω → Evolution d) (hS : ∀ ω, SolvesCauchy (trapHamiltonian K (Q.points ω)) (S ω)) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop, 2 ≤ m ∧
      ∀ x : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m →
      ∀ (P : ℝ), 0 ≤ P → P ≤ (m:ℝ)-2 → ∀ f : Space d → ℝ, SpatialLipschitz P f →
      ∀ t, 0 ≤ t → t ≤ (m:ℝ)*trapTime m →
        |S ω t f x-f x+trapOscillator m*t| ≤ ((m:ℝ)+P)*trapDistance m := by
  filter_upwards [trap_geometry_ae hd Q] with ω hgood
  filter_upwards [hgood] with m hm
  refine ⟨hm.1,?_⟩
  intro x hx P hP hPm f hf t ht htT
  obtain ⟨z,hz,hzx,hhigh⟩ := hm.2 x hx
  have hR := trapScale_pos m
  have hR2 := trapScale_two_le m
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm.1
  have hT : 0 < (m:ℝ)*trapTime m := by unfold trapTime; positivity
  have hD : 0 < trapDistance m := by unfold trapDistance; positivity
  have hDT : trapDistance m ≤ (m:ℝ)*trapTime m/2 := by
    unfold trapDistance trapTime
    have hh : (2:ℝ) ≤ (m:ℝ)*trapScale m := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (trapScale m))]
  exact trap_error K (Q.locallyBounded ω) (hS ω) hm.1 hz hT hD hDT hP hPm hf hzx hhigh t ht htT

/-- Rescale C2 at the chosen time. -/
theorem trap_rescaled_bound {S : Evolution d} {m : ℕ} {P : ℝ} {g : Space d → ℝ}
    (hP : 0 ≤ P) (hg : SpatialLipschitz P g)
    (h : ∀ x : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m →
      ∀ P : ℝ, 0 ≤ P → P ≤ (m:ℝ)-2 → ∀ f : Space d → ℝ, SpatialLipschitz P f →
      ∀ t, 0 ≤ t → t ≤ (m:ℝ)*trapTime m →
        |S t f x-f x+trapOscillator m*t| ≤ ((m:ℝ)+P)*trapDistance m)
    (hPm : P ≤ (m:ℝ)-2) :
    ∀ x : Space d, ‖x‖ ≤ m → ∀ t : ℝ, 0 ≤ t → t ≤ (m:ℝ) →
      |rescaledEvolution S (trapTime m)⁻¹ t g x-g x+trapOscillator m*t| ≤
        ((m:ℝ)+P)/trapScale m := by
  intro x hx t ht htM
  let R := trapScale m
  let ε := (trapTime m)⁻¹
  have hR : 0 < R := trapScale_pos m
  have hε : 0 < ε := by unfold ε trapTime; positivity
  have hε' : ε⁻¹ = trapTime m := inv_inv _
  let f : Space d → ℝ := fun y => g (ε • y)/ε
  have hf := scaledDatum_lipschitz hε hg
  have hball : ‖ε⁻¹ • x‖ ≤ (m:ℝ)*trapTime m := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hε.le),hε']
    exact (mul_le_mul_of_nonneg_left hx (by unfold trapTime; positivity)).trans_eq (mul_comm _ _)
  have ht' : t/ε ≤ (m:ℝ)*trapTime m := by
    rw [div_eq_mul_inv,hε']
    exact mul_le_mul_of_nonneg_right htM (by unfold trapTime; positivity)
  have hlocal := h (ε⁻¹ • x) hball P hP hPm f hf (t/ε) (div_nonneg ht hε.le) ht'
  have he : ε*(S (t/ε) f (ε⁻¹ • x)-f (ε⁻¹ • x)+trapOscillator m*(t/ε)) =
      rescaledEvolution S ε t g x-g x+trapOscillator m*t := by
    unfold rescaledEvolution f
    rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    field_simp
  change |rescaledEvolution S ε t g x-g x+trapOscillator m*t| ≤ _
  rw [← he,abs_mul,abs_of_pos hε]
  calc
    _ ≤ ε*(((m:ℝ)+P)*trapDistance m) := mul_le_mul_of_nonneg_left hlocal hε.le
    _ = _ := by unfold ε trapDistance trapTime; field_simp

theorem trap_affine_bound {S : Evolution d} {m : ℕ} {P : ℝ}
    (hP : 0 ≤ P) (hPm : P ≤ (m:ℝ)-2)
    (h : ∀ x : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m →
      ∀ P : ℝ, 0 ≤ P → P ≤ (m:ℝ)-2 → ∀ f : Space d → ℝ, SpatialLipschitz P f →
      ∀ t, 0 ≤ t → t ≤ (m:ℝ)*trapTime m →
        |S t f x-f x+trapOscillator m*t| ≤ ((m:ℝ)+P)*trapDistance m) :
    ∀ x p : Space d, ‖x‖ ≤ (m:ℝ)*trapTime m → ‖p‖ ≤ P →
      |affineDecrease S (trapTime m) x p-trapOscillator m| ≤ ((m:ℝ)+P)/trapScale m := by
  intro x p hx hp
  have hT : 0 < trapTime m := pow_pos (trapScale_pos m) 3
  have hm1 : 1 ≤ (m:ℝ) := by linarith
  have hlocal := h x hx P hP hPm (plane p) (plane_lipschitz hp) (trapTime m) hT.le
    (by nlinarith)
  unfold affineDecrease decrease
  rw [sub_div, show plane p x / trapTime m-S (trapTime m) (plane p) x / trapTime m-
    trapOscillator m = -(S (trapTime m) (plane p) x-plane p x+
      trapOscillator m*trapTime m)/trapTime m by field_simp; ring,abs_div,abs_neg,abs_of_pos hT]
  calc
    _ ≤ ((m:ℝ)+P)*trapDistance m/trapTime m := div_le_div_of_nonneg_right hlocal hT.le
    _ = _ := by unfold trapDistance trapTime; field_simp

/-- H2 gives both real-time extremal limits at zero slope for the actual
Poisson Hamiltonian. -/
theorem trap_H2_ae (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d)) (K : TrapKernel d) (S : Ω → Evolution d)
    (hS : ∀ ω, SolvesCauchy (trapHamiltonian K (Q.points ω)) (S ω)) :
    ∀ᵐ ω ∂μ, Filter.liminf (fun t : ℝ => affineDecrease (S ω) t 0 0) atTop = 0 ∧
      Filter.limsup (fun t : ℝ => affineDecrease (S ω) t 0 0) atTop = 1 := by
  filter_upwards [trap_uniform_error_ae hd Q K S hS] with ω hgood
  apply trap_oscillation
  · intro t ht
    obtain ⟨hx,hp⟩ := trap_comparison_moduli K (Q.locallyBounded ω)
    have hb := cauchy_unit_barriers (hS ω) hx hp (P := 0) le_rfl
      (plane_lipschitz (p := (0 : Space d)) (by simp))
      (fun p x _ => (trapHamiltonian_range K (Q.locallyBounded ω) p x).2)
      (fun p x _ => (trapHamiltonian_range K (Q.locallyBounded ω) p x).1) 0 t ht.le
    unfold affineDecrease decrease
    rw [le_div_iff₀ ht,div_le_iff₀ ht]
    constructor <;> linarith [hb.1,hb.2]
  · filter_upwards [hgood] with m hm
    have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm.1
    simpa using trap_affine_bound (P := 0) le_rfl (by linarith) hm.2 0 0
      (by simp [trapTime, mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (trapScale_pos m).le 3)]) (by simp)

/-- G10 and C4 need uniform contraction for the rescaled data too. -/
theorem scaledEvolution_contraction {S : Evolution d}
    (hcon : ∀ g f, UniformContinuous g → UniformContinuous f → ∀ e,
      (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |S t g x-S t f x| ≤ e)
    {ε : ℝ} (hε : 0 < ε) {g f : Space d → ℝ} (hg : UniformContinuous g) (hf : UniformContinuous f)
    {e : ℝ} (he : ∀ x, |g x-f x| ≤ e) (x : Space d) {t : ℝ} (ht : 0 ≤ t) :
    |rescaledEvolution S ε t g x-rescaledEvolution S ε t f x| ≤ e := by
  let g' : Space d → ℝ := fun y => g (ε • y)/ε
  let f' : Space d → ℝ := fun y => f (ε • y)/ε
  have hg' : UniformContinuous g' := (hg.comp (uniformContinuous_const_smul ε)).div_const' _
  have hf' : UniformContinuous f' := (hf.comp (uniformContinuous_const_smul ε)).div_const' _
  have he' : ∀ y, |g' y-f' y| ≤ e/ε := by
    intro y
    unfold g' f'
    rw [← sub_div,abs_div,abs_of_pos hε]
    exact div_le_div_of_nonneg_right (he _) hε.le
  have hh := hcon g' f' hg' hf' (e/ε) he' (ε⁻¹ • x) (t/ε) (div_nonneg ht hε.le)
  unfold rescaledEvolution
  rw [← mul_sub,abs_mul,abs_of_pos hε]
  exact (mul_le_mul_of_nonneg_left hh hε.le).trans_eq (by field_simp)

end FiniteRange.HJ
