import FiniteRange.HJ.TrapEndpoint

noncomputable section

namespace FiniteRange.HJ

open Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem trap_error_tends_to_zero (P : ℝ) :
    Tendsto (fun m : ℕ => ((m:ℝ)+P)/trapScale m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => P*(trapScale m)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp trapScale_tendsto)
  simpa only [add_div,div_eq_mul_inv,add_zero,add_mul] using trap_relative_error_tendsto.add ht

/-- C4, the common event with uniform affine error and arbitrary
uniformly continuous data. Both tolerances are uniform on compact
spatial and time boxes including time zero. -/
theorem trap_C4_ae (X9 : ApproximationX9 d) (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d)) (K : TrapKernel d) (S : Ω → Evolution d)
    (hS : ∀ ω, SolvesCauchy (trapHamiltonian K (Q.points ω)) (S ω))
    (hcon : ∀ ω g f, UniformContinuous g → UniformContinuous f → ∀ e,
      (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |S ω t g x-S ω t f x| ≤ e) :
    ∀ᵐ ω ∂μ,
      (∀ P J η : ℝ, 0 ≤ P → 0 ≤ J → 0 < η →
        ∀ᶠ m : ℕ in atTop, ∀ x p : Space d, ‖x‖ ≤ J*trapTime m → ‖p‖ ≤ P →
          |affineDecrease (S ω) (trapTime m) x p-trapOscillator m| ≤ η) ∧
      ∀ g : Space d → ℝ, UniformContinuous g → ∀ R T η : ℝ, 0 ≤ R → 0 ≤ T → 0 < η →
        ∀ᶠ m : ℕ in atTop, ∀ x : Space d, ‖x‖ ≤ R → ∀ t : ℝ, 0 ≤ t → t ≤ T →
          |rescaledEvolution (S ω) (trapTime m)⁻¹ t g x-g x+trapOscillator m*t| ≤ η := by
  filter_upwards [trap_uniform_error_ae hd Q K S hS] with ω hgood
  have hev : ∀ A : ℝ, ∀ᶠ m : ℕ in atTop, A ≤ (m:ℝ) := fun A =>
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)
  constructor
  · intro P J η hP hJ hη
    filter_upwards [hgood,hev (P+2),hev J,(trap_error_tends_to_zero P).eventually (Iio_mem_nhds hη)]
      with m hm hp hj herr
    intro x p hx hq
    have hpm : P ≤ (m:ℝ)-2 := by linarith
    have hx' := hx.trans (mul_le_mul_of_nonneg_right hj (pow_nonneg (trapScale_pos m).le 3))
    exact (trap_affine_bound hP hpm hm.2 x p hx' hq).trans herr.le
  · intro g hg R T η hR hT hη
    obtain ⟨f,P,hP,hf,hclose⟩ := X9 g hg (η/4) (by positivity)
    have hfu := spatialLipschitz_uniformContinuous hP hf
    filter_upwards [hgood,hev (P+2),hev R,hev T,
      (trap_error_tends_to_zero P).eventually (Iio_mem_nhds (show 0 < η/2 by positivity))]
      with m hm hp hr ht herr
    have hPm : P ≤ (m:ℝ)-2 := by linarith
    intro x hx t ht0 htT
    have ha := trap_rescaled_bound hP hf hm.2 hPm x (hx.trans hr) t ht0 (htT.trans ht)
    let ε := (trapTime m)⁻¹
    have hε : 0 < ε := inv_pos.mpr (pow_pos (trapScale_pos m) 3)
    have hgf := scaledEvolution_contraction (hcon ω) hε hg hfu
      (fun x => by rw [abs_sub_comm]; exact hclose x) x ht0
    have he : rescaledEvolution (S ω) ε t g x-g x+trapOscillator m*t =
        (rescaledEvolution (S ω) ε t g x-rescaledEvolution (S ω) ε t f x)+
        (rescaledEvolution (S ω) ε t f x-f x+trapOscillator m*t)+(f x-g x) := by ring
    change |rescaledEvolution (S ω) ε t g x-g x+trapOscillator m*t| ≤ η
    rw [he]
    apply (abs_add_le _ _).trans
    have htri := abs_add_le
      (rescaledEvolution (S ω) ε t g x-rescaledEvolution (S ω) ε t f x)
      (rescaledEvolution (S ω) ε t f x-f x+trapOscillator m*t)
    change |rescaledEvolution (S ω) ε t f x-f x+trapOscillator m*t| ≤ _ at ha
    linarith [hclose x]

/-- Both deterministic subsequences give the stated locally uniform
limits for all uniformly continuous data on the same event. -/
theorem trap_alternating_ae (X9 : ApproximationX9 d) (hd : 1 ≤ d)
    (Q : TrapPoissonLaw (d := d) μ (trapIntensity d)) (K : TrapKernel d) (S : Ω → Evolution d)
    (hS : ∀ ω, SolvesCauchy (trapHamiltonian K (Q.points ω)) (S ω))
    (hcon : ∀ ω g f, UniformContinuous g → UniformContinuous f → ∀ e,
      (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |S ω t g x-S ω t f x| ≤ e) :
    ∀ᵐ ω ∂μ, ∀ g : Space d → ℝ, UniformContinuous g →
      ∀ R T : ℝ, 0 ≤ R → 0 ≤ T →
        TendstoUniformlyOn
          (fun (n : ℕ) (z : SpaceTime d) => rescaledEvolution (S ω) (trapTime (2*n))⁻¹ z.2 g z.1)
          (fun z => g z.1) atTop {z | ‖z.1‖ ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ T} ∧
        TendstoUniformlyOn
          (fun (n : ℕ) (z : SpaceTime d) => rescaledEvolution (S ω) (trapTime (2*n+1))⁻¹ z.2 g z.1)
          (fun z => g z.1-z.2) atTop {z | ‖z.1‖ ≤ R ∧ 0 ≤ z.2 ∧ z.2 ≤ T} := by
  filter_upwards [trap_C4_ae X9 hd Q K S hS hcon] with ω hgood
  intro g hg R T hR hT
  constructor <;> rw [Metric.tendstoUniformlyOn_iff] <;> intro η hη
  · filter_upwards [even_indices_tendsto.eventually (hgood.2 g hg R T (η/2) hR hT (half_pos hη))]
      with n hn z hz
    have hm : Even (2*n) := ⟨n,by omega⟩
    have hh := hn z.1 hz.1 z.2 hz.2.1 hz.2.2
    rw [trapOscillator_even hm,zero_mul,add_zero] at hh
    rw [Real.dist_eq,abs_sub_comm]
    exact hh.trans_lt (by linarith)
  · filter_upwards [odd_indices_tendsto.eventually (hgood.2 g hg R T (η/2) hR hT (half_pos hη))]
      with n hn z hz
    have hm : Odd (2*n+1) := ⟨n,by omega⟩
    have hh := hn z.1 hz.1 z.2 hz.2.1 hz.2.2
    rw [trapOscillator_odd hm,one_mul] at hh
    rw [Real.dist_eq,abs_sub_comm]
    exact (show |rescaledEvolution (S ω) (trapTime (2*n+1))⁻¹ z.2 g z.1-(g z.1-z.2)| ≤ η/2 by
      rw [show rescaledEvolution (S ω) (trapTime (2*n+1))⁻¹ z.2 g z.1-(g z.1-z.2) =
        rescaledEvolution (S ω) (trapTime (2*n+1))⁻¹ z.2 g z.1-g z.1+z.2 by ring]
      exact hh).trans_lt (by linarith)

end FiniteRange.HJ
