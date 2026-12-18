import FiniteRange.HJ.RayContact
import FiniteRange.HJ.RandomField
import Mathlib.MeasureTheory.Measure.Real

noncomputable section

namespace FiniteRange.HJ

open Set Metric MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Quantitative closeness to the prescribed end of the ray, from the
radial and angular restrictions obtained in A9. -/
theorem ray_alignment {e z : Space d} {L h M δ T : ℝ}
    (he : ‖e‖ = 1) (hL : 0 ≤ L) (_hM : 0 ≤ M) (_hh : 0 ≤ h)
    (hnear : L-M*h ≤ ‖z‖) (hfar : ‖z‖ ≤ L)
    (halign : ‖z‖-plane e z ≤ δ*(4*‖z‖+T)) (hδ : 0 ≤ δ) :
    ‖z-L•e‖^2 ≤ (M*h)^2 + 2*L*δ*(4*L+T) := by
  have hnorm : ‖z-L•e‖^2 = ‖z‖^2+L^2-2*L*plane e z := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hL, he, mul_one,
      real_inner_smul_right, real_inner_comm, plane]
    ring
  rw [hnorm]
  have hgap : 0 ≤ L-‖z‖ := sub_nonneg.mpr hfar
  have hstep : L-‖z‖ ≤ M*h := by linarith
  have hsq := pow_le_pow_left₀ hgap hstep 2
  have hangle : ‖z‖-plane e z ≤ δ*(4*L+T) :=
    halign.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  nlinarith [mul_le_mul_of_nonneg_left hangle (show 0 ≤ 2*L by positivity)]

set_option maxHeartbeats 1000000 in
/-- One good short-time observation event and a contact force all K large
decreases along a rounded ray. Constants are explicit so δ and τ can be
chosen before selecting the large time. -/
theorem ray_observations_rounded
    {b : ℝ → Space d → Space d → ℝ} {P M r δ τ T β c a₀ g C mesh : ℝ}
    {p e y y₀ : Space d} {N : ℕ}
    (hN : 1 ≤ N) (hM : 0 < M) (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ < 1/2)
    (hτ : 0 < τ) (hτδ : τ < δ) (hT : 0 < T) (hβ : 0 < β)
    (_hmesh : 0 ≤ mesh) (hC : 0 ≤ C)
    (he : ‖e‖ = 1) (hp : ‖p‖ ≤ P)
    (hQ : ∀ ξ : Space d, ‖ξ-(p+r•e)‖ ≤ r-r*δ → ‖ξ‖ ≤ P)
    (hgap : r*M^2*τ < δ*β)
    (hc : a₀-g/4 < c)
    (hderr : (r*δ)*(16*(N:ℝ)*M+3*M+1) ≤ g/8)
    (hrounderr : C*(M*δ+Real.sqrt (8*(N:ℝ)*M*δ*(16*(N:ℝ)*M+1))+mesh) ≤ g/8)
    (hround : ‖y-y₀‖ ≤ mesh*T)
    (hspace : ∀ x z, |b T x p-b T z p| ≤ C*‖x-z‖/T)
    (hcontact : ContactAt b M P (5*(N:ℝ)*M*T) (2*r*δ) c (p+(r*δ)•e) y)
    (hshort : ∀ z : Space d, ‖z‖ ≤ 5*(N:ℝ)*M*T → ∀ ξ : Space d,
      ‖ξ-(p+r•e)‖ ≤ r-r*δ → b (τ*T) (y+z) ξ ≤ c-β) :
    ∀ j < N, a₀-g/2 < b T (y₀+(4*((j+1:ℕ):ℝ)*M*T)•e) p := by
  intro j hj
  let L := 4*((j+1:ℕ):ℝ)*M*T
  let h := τ*T
  have hL : 0 < L := by dsimp [L]; positivity
  have hh : 0 < h := mul_pos hτ hT
  have hcast : ((j+1:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have hLbound : L ≤ 4*(N:ℝ)*M*T := by
    dsimp [L]
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hM.le) hT.le]
  have hLR : L+M*T ≤ 5*(N:ℝ)*M*T := by
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN' hM.le) hT.le]
  have hstep : r*M^2*h^2/(2*δ*T) < β*h := by
    apply (div_lt_iff₀ (show 0 < 2*δ*T by positivity)).mpr
    have heq : r*M^2*h^2 = (r*M^2*τ)*(τ*T^2) := by dsimp [h]; ring
    rw [heq]
    have hm := mul_lt_mul_of_pos_right hgap (show 0 < τ*T^2 by positivity)
    dsimp [h]
    nlinarith [mul_pos (mul_pos hδ hβ) (show 0 < τ*T^2 by positivity)]
  obtain ⟨z, hnear,hzL,halign,hdec⟩ := ray_contact_observation
    hM hr hδ hδ1 hT hh hβ hL hLR hstep he hp hQ hcontact
    (fun z hz ξ hξ => hshort z (hz.trans (by linarith [mul_pos hM hT])) ξ hξ)
  have herr := ray_alignment he hL.le hM.le hh.le hnear.le hzL halign hδ.le
  let B := 8*(N:ℝ)*M*δ*(16*(N:ℝ)*M+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdist : ‖z-L•e‖ ≤ T*(M*δ+Real.sqrt B) := by
    have hstep' : M*h ≤ T*(M*δ) := by
      dsimp [h]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτδ.le hM.le) hT.le]
    have hL1 : 2*L ≤ 8*(N:ℝ)*M*T := by linarith
    have hL2 : 4*L+T ≤ (16*(N:ℝ)*M+1)*T := by nlinarith
    have hangle : 2*L*δ*(4*L+T) ≤ T^2*B := by
      dsimp [B]
      calc
        _ ≤ (8*(N:ℝ)*M*T)*δ*((16*(N:ℝ)*M+1)*T) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hL1 hδ.le) hL2
            (by positivity) (by positivity)
        _ = _ := by ring
    have hsquare : (M*h)^2 ≤ (T*(M*δ))^2 :=
      pow_le_pow_left₀ (mul_nonneg hM.le hh.le) hstep' 2
    have htot : ‖z-L•e‖^2 ≤ (T*(M*δ+Real.sqrt B))^2 := by
      have heq := Real.sq_sqrt hB
      have hcross := mul_nonneg (show 0 ≤ M*δ by positivity) (Real.sqrt_nonneg B)
      nlinarith only [herr, hsquare, hangle, mul_nonneg (sq_nonneg T) hcross, congrArg (fun x : ℝ => T^2*x) heq]
    by_contra! hbad
    have hpos : 0 ≤ T*(M*δ+Real.sqrt B) := by positivity
    nlinarith only [htot, mul_pos (sub_pos.mpr hbad) (add_pos_of_pos_of_nonneg (hpos.trans_lt hbad) hpos)]
  have hdec' : b T (y+z) p ≥ c-(r*δ)*(16*(N:ℝ)*M+3*M+1) := by
    have hfactor : 3*(r*δ)*(‖z‖+M*T)+(r*δ)*(‖z‖+T) ≤
        T*((r*δ)*(16*(N:ℝ)*M+3*M+1)) := by
      have hz' := hzL.trans hLbound
      nlinarith [mul_le_mul_of_nonneg_left hz' (show 0 ≤ r*δ by positivity)]
    by_contra! hb
    nlinarith [mul_lt_mul_of_pos_left hb hT]
  have hroundZ : ‖y+z-(y₀+L•e)‖ ≤ T*(M*δ+Real.sqrt B+mesh) := by
    rw [show y+z-(y₀+L•e) = (y-y₀)+(z-L•e) by abel]
    exact (norm_add_le _ _).trans (by nlinarith)
  have hdiff := (abs_le.mp (hspace (y+z) (y₀+L•e))).2
  have he' : C*‖y+z-(y₀+L•e)‖/T ≤ C*(M*δ+Real.sqrt B+mesh) := by
    apply (div_le_iff₀ hT).mpr
    nlinarith [mul_le_mul_of_nonneg_left hroundZ hC]
  change a₀-g/2 < b T (y₀+L•e) p
  dsimp [B] at *
  linarith

/-- Distinct prescribed centers on a ray are separated by at least 4MT.
The entire preceding union of dependence balls is therefore separated
from the next ball by at least 2MT. -/
theorem ray_dependence_separation (a e : Space d) {M T ρ : ℝ}
    (hM : 0 < M) (hT : 0 < T) (he : ‖e‖ = 1) (hρ : ρ < 2*M*T) (i : ℕ) :
    SeparatedBy ρ
      (⋃ j ∈ Finset.range i, Metric.closedBall (a+(4*((j+1:ℕ):ℝ)*M*T)•e) (M*T))
      (Metric.closedBall (a+(4*((i+1:ℕ):ℝ)*M*T)•e) (M*T)) := by
  refine ⟨2*M*T, hρ, ?_⟩
  intro x hx y hy
  obtain ⟨j,hj,hjx⟩ := mem_iUnion₂.mp hx
  have hji : j < i := Finset.mem_range.mp hj
  let z₁ := a+(4*((j+1:ℕ):ℝ)*M*T)•e
  let z₂ := a+(4*((i+1:ℕ):ℝ)*M*T)•e
  have hdist : 4*M*T ≤ dist z₂ z₁ := by
    rw [dist_eq_norm]
    have heq : z₂-z₁ = ((4*((i+1:ℕ):ℝ)*M*T)-(4*((j+1:ℕ):ℝ)*M*T))•e := by
      dsimp [z₂,z₁]
      rw [sub_smul]
      abel
    rw [heq,norm_smul,Real.norm_eq_abs,he,mul_one]
    have hji' : ((j+1:ℕ):ℝ)+1 ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (show j+1+1 ≤ i+1 by omega)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hji' (by norm_num : 0 ≤ (4:ℝ))) hM.le) hT.le
    exact (by linarith : 4*M*T ≤ 4*((i+1:ℕ):ℝ)*M*T-4*((j+1:ℕ):ℝ)*M*T).trans (le_abs_self _)
  have hx' : dist x z₁ ≤ M*T := hjx
  have hy' : dist y z₂ ≤ M*T := hy
  have hxy := dist_triangle z₂ y x
  have hzz := dist_triangle z₂ x z₁
  rw [dist_comm z₂ y, dist_comm y x] at hxy
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The probability of all high decreases on a fixed rounded ray. This
uses finite-range independence against the entire union of preceding
balls, as required by A9. -/
theorem ray_trials_probability {H : Ω → Hamiltonian d} {M T ρ p₀ : ℝ}
    (hM : 0 < M) (hT : 0 < T) (hρ : ρ < 2*M*T)
    (a e : Space d) (he : ‖e‖ = 1)
    (hdep : ∀ E F : Set (Space d), MeasurableSet E → MeasurableSet F →
      SeparatedBy ρ E F → Indep (restrictionSigma H E) (restrictionSigma H F) μ)
    (E : Space d → Set Ω)
    (hloc : ∀ x, MeasurableSet[restrictionSigma H (Metric.closedBall x (M*T))] (E x))
    (hp : 0 ≤ p₀) (hpr : ∀ x, μ.real (E x) ≤ p₀) (N : ℕ) :
    μ.real {ω | ∀ j < N, ω ∈ E (a+(4*((j+1:ℕ):ℝ)*M*T)•e)} ≤ p₀^N := by
  let x : ℕ → Space d := fun j => a+(4*((j+1:ℕ):ℝ)*M*T)•e
  change μ.real {ω | ∀ j < N, ω ∈ E (x j)} ≤ p₀^N
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simpa using hpr (x 0)
    have hE : {ω | ∀ j < n+1, ω ∈ E (x j)} =
        {ω | ∀ j < n, ω ∈ E (x j)} ∩ E (x n) := by
      ext ω
      simp only [mem_setOf_eq, mem_inter_iff]
      exact ⟨fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩,
        fun h j hj => if he : j=n then he.symm ▸ h.2 else h.1 j (by omega)⟩
    let F := ⋃ j ∈ Finset.range n, Metric.closedBall (x j) (M*T)
    have hFm : MeasurableSet F :=
      MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => measurableSet_closedBall)
    have hsep : SeparatedBy ρ F (Metric.closedBall (x n) (M*T)) :=
      ray_dependence_separation a e hM hT he hρ n
    have hind := hdep F _ hFm measurableSet_closedBall hsep
    have hprev : MeasurableSet[restrictionSigma H F] {ω | ∀ j < n, ω ∈ E (x j)} := by
      rw [show {ω | ∀ j < n, ω ∈ E (x j)} = ⋂ j ∈ Finset.range n, E (x j) by ext ω; simp]
      apply MeasurableSet.biInter (Finset.countable_toSet _)
      intro j hj
      have hsub : Metric.closedBall (x j) (M*T) ⊆ F :=
        fun y hy => mem_iUnion₂.mpr ⟨j,hj,hy⟩
      exact restrictionSigma_mono H hsub _ (hloc (x j))
    have hi := (indep_iff_forall_indepSet μ).mp hind _ _ hprev (hloc (x n))
    rw [hE, measureReal_def, hi.measure_inter_eq_mul, ENNReal.toReal_mul, pow_succ]
    exact mul_le_mul ih (hpr _) measureReal_nonneg (pow_nonneg hp _)

end FiniteRange.HJ
