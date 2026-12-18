import FiniteRange.Games.Assembly.ContactDecay
import FiniteRange.Games.RecordContact

/-! H6. A record initiated at any start in the proportional ball
gives a contact whose center is covered by a fixed finite net. -/
open MeasureTheory ProbabilityTheory Filter
namespace FiniteRange.Games
open FiniteRange.Shared
noncomputable section

theorem two_factor_cost (d i : ℕ) :
    netConstant d * ((contactFactor (i+1):ℝ)*contactFactor i)^d ≤
      ampCost (netConstant d) d i ^ 2 := by
  have hC := netConstant_one d
  have hC' := zero_lt_one.trans_le hC
  have h₁ : (contactFactor (i+1):ℝ) ≤ 4 * contactFactor i := by exact_mod_cast factor_ratio i
  refine le_trans ?_ (le_self_pow₀ (cost_ge_one hC d i) (by decide : (2:ℕ) ≠ 0))
  have h₂ : (4:ℝ)^d ≤ 2*4^(2*d) :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : d ≤ 2*d)).trans
      (by linarith [show 0 ≤ (4:ℝ)^(2*d) by positivity])
  calc
    _ ≤ netConstant d * (4 * (contactFactor i:ℝ)^2)^d := by
      rw [sq,← mul_assoc]
      gcongr
    _ = 4^d * (netConstant d * (contactFactor i:ℝ)^(2*d)) := by
      rw [mul_pow,← pow_mul,mul_left_comm]
    _ ≤ _ := by
      unfold ampCost coverCost
      exact mul_le_mul h₂ (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
        (by positivity) (by positivity)

namespace TranslateModel
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem record_cover (p q : X →+ ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hlin : ∀ x y, q x-p x-(q y-p y) ≤ u*dist x y)
    {M : ℝ} (hM : 0 ≤ M)
    (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M)
    (c η : ℝ) {s : ℕ} (hs : 0 < s) (i N : ℕ) (hN : 0 < N)
    (hlarge : N < contactAge s (i+2))
    (hscale : m.D*contactAge s i+(M+|c|)*contactAge s i ≤ η*N) :
    μ.real (m.hit p N N (Set.Ioi (c+η)) 0) ≤
      ampCost (netConstant d) d i ^ 2 * m.contactProb p q u c s i := by
  classical
  have hp := age_pos hs i
  have hD := m.pos
  have hr : 0 < m.D * contactAge s i := by positivity
  have hV := (aperture_bounds hu i).1
  have hv := hu.trans hV
  have hv' (x y : X) : q x-p x-(q y-p y) ≤ aperture u i*dist x y :=
    (hlin x y).trans (mul_le_mul_of_nonneg_right hV dist_nonneg)
  have hR : m.D*(contactAge s (i+2):ℝ) =
      ((contactFactor (i+1):ℝ)*contactFactor i)*(m.D*contactAge s i) := by
    rw [contactAge,contactAge,Nat.cast_mul,Nat.cast_mul]
    ring
  have hf (j : ℕ) : (1:ℝ) ≤ contactFactor j := by
    exact_mod_cast (show 1 ≤ contactFactor j by have := factor_lower j; omega)
  obtain ⟨F,hcard,hnet⟩ := double_net m.embed m.iso (0:X) hr
    (one_le_mul_of_one_le_of_one_le (hf (i+1)) (hf i)) hR
  let A : Set Ω := m.hit p N N (Set.Ioi (c+η)) 0
  let P : Set Ω := {ω | ∀ x i j, |((m.game ω).tilt p).reward x i j| ≤ M}
  have he : A =ᵐ[μ] (A ∩ P : Set Ω) := by
    filter_upwards [hpay] with ω hω
    exact propext ⟨fun h => ⟨h,hω⟩,fun h => h.1⟩
  rw [measureReal_congr he]
  refine le_trans (cover_probability
    (E := m.contact p q (aperture u i) c (m.D*contactAge s i)) F ?_
    (fun a _ => (m.contact_law p q hv hv' c hr.le a).le))
    (mul_le_mul_of_nonneg_right (hcard.trans (two_factor_cost d i)) measureReal_nonneg)
  rintro ω ⟨⟨x,hx,hhigh⟩,hω⟩
  have ht := (lt_div_iff₀ (by positivity : 0 < (N:ℝ))).mp
    (show c+η < ((m.game ω).tilt p).total m.rule N x / N from hhigh)
  obtain ⟨y,hy,W,_,hw⟩ := (m.game ω).high_horizon_contact m.rule p q m.jump m.pos
    c N x (contactAge s i) _ hv' hM hω ht hscale (m.finite x (m.D*N)).toFinset
    (fun z => (m.finite x (m.D*N)).mem_toFinset)
  have hle := mul_le_mul_of_nonneg_left (show (N:ℝ) ≤ contactAge s (i+2) by exact_mod_cast hlarge.le) hD.le
  obtain ⟨a,ha,hya⟩ := hnet y (by
    linarith [dist_triangle y x 0,mul_le_mul_of_nonneg_right m.one_le (Nat.cast_nonneg (α := ℝ) N)])
  exact ⟨a,ha,y,hya,W,hw⟩

end TranslateModel
end
end FiniteRange.Games
