import FiniteRange.Games.AlmostAdditive
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed

/-! O1: the dyadic near-additivity argument retains the sharper
sqrt(log(2n)/n) bias, rather than using only a power-saving corollary. -/

open Filter Topology

namespace FiniteRange.Games

noncomputable section

theorem sqrt_log_power_bound {x : ℝ} (hx : 1≤x) :
    Real.sqrt (x*Real.log (2*x)) ≤ 2*x^(3/4:ℝ) := by
  have hx' : 0<x := by linarith
  have hlog := Real.log_le_rpow_div (x := 2*x) (ε := 1/2) (by positivity) (by norm_num)
  rw [← Real.sqrt_eq_rpow,Real.sqrt_mul (by norm_num : 0≤(2:ℝ))] at hlog
  have h₂ : Real.sqrt 2≤2 := by
    have h := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    nlinarith [Real.sqrt_nonneg 2]
  have hs : Real.log (2*x)≤4*Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg x)
    linarith
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs hx'.le)
  have he : Real.sqrt (x*(4*Real.sqrt x))=2*x^(3/4:ℝ) := by
    have he' : x*Real.sqrt x=x^(3/2:ℝ) := by
      calc
        _ = x^(1:ℝ)*x^(1/2:ℝ) := by rw [Real.rpow_one,Real.sqrt_eq_rpow]
        _ = _ := by rw [← Real.rpow_add hx']; norm_num
    rw [show x*(4*Real.sqrt x)=4*(x*Real.sqrt x) by ring,
      Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),he']
    have h₄ : Real.sqrt 4=2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num : 0≤(2:ℝ))]
    rw [h₄,Real.sqrt_eq_rpow,← Real.rpow_mul hx'.le]
    norm_num
  exact h.trans_eq he

/-- Near-additive normalized means converge and have the precise dyadic
bias bound, with an absolute factor depending only on the logarithmic
near-additivity constant. -/
theorem log_near_additive_mean_limit (a : ℕ → ℝ) {C : ℝ} (hC : 0≤C)
    (hadd : ∀ n m : ℕ, 0<n → 0<m →
      |a (n+m)-a n-a m|≤C*Real.sqrt ((n+m:ℕ)*Real.log (2*(n+m:ℕ)))) :
    ∃ h K : ℝ, 0≤K ∧ Tendsto (meanRate a) atTop (𝓝 h) ∧
      ∀ n : ℕ, 0<n → |meanRate a n-h|≤K*Real.sqrt (Real.log (2*n)/n) := by
  have hp (n m : ℕ) (hn : 0<n) (hm : 0<m) :
      |a (n+m)-a n-a m|≤(2*C)*((n+m:ℕ):ℝ)^(1-(1/4:ℝ)) := by
    have h := sqrt_log_power_bound (x := ((n+m:ℕ):ℝ)) (by exact_mod_cast (show 1≤n+m by omega))
    exact (hadd n m hn hm).trans (by nlinarith [mul_le_mul_of_nonneg_left h hC])
  obtain ⟨h,hlim,_⟩ := almostAdditive_mean_limit a (C := 2*C) (β := 1/4)
    (by positivity) (by norm_num) (by norm_num) hp
  let r := (Real.sqrt 2)⁻¹
  have hr₀ : 0<r := by positivity
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀ (by
    have h := Real.sq_sqrt (by norm_num : 0≤(2:ℝ)); nlinarith [Real.sqrt_nonneg 2])
  let d := fun j : ℕ => ((j:ℝ)+2)*r^j
  have hsd : Summable d := by
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
      (by rwa [Real.norm_of_nonneg hr₀.le])
    have h₂ := (summable_geometric_of_lt_one hr₀.le hr₁).mul_left (2:ℝ)
    have he : d=(fun j : ℕ => (j:ℝ)^1*r^j)+(fun j : ℕ => 2*r^j) := by
      funext j
      change ((j:ℝ)+2)*r^j=(j:ℝ)^1*r^j+2*r^j
      ring
    rw [he]
    exact h₁.add h₂
  let K := C*∑' j, d j
  have hK : 0≤K := mul_nonneg hC (tsum_nonneg fun j => by dsimp [d]; positivity)
  refine ⟨h,K,hK,hlim,?_⟩
  intro n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog : 0<Real.log (2*(n:ℝ)) := Real.log_pos (by linarith)
  let b := Real.sqrt (Real.log (2*(n:ℝ))/n)
  have hsd' : Summable (fun j => C*b*d j) := hsd.mul_left _
  have hpow : Tendsto (fun j : ℕ => 2^j*n) atTop atTop :=
    tendsto_atTop.mpr (fun k => by
      have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by norm_num)).eventually_ge_atTop k
      filter_upwards [h] with j hj
      exact hj.trans (Nat.le_mul_of_pos_right _ hn))
  have hstep (j : ℕ) : dist (meanRate a (2^j*n)) (meanRate a (2^(j+1)*n)) ≤ C*b*d j := by
    let k := 2^j*n
    have hk : 0<k := Nat.mul_pos (by positivity) hn
    have hk' : 0<(k:ℝ) := by exact_mod_cast hk
    have he : 2^(j+1)*n=k+k := by dsimp [k]; rw [pow_succ]; ring
    rw [he,Real.dist_eq,abs_sub_comm]
    change |meanRate a (k+k)-meanRate a k|≤_
    unfold meanRate
    rw [show a (k+k)/((k+k:ℕ):ℝ)-a k/(k:ℝ)=
      (a (k+k)-a k-a k)/((k+k:ℕ):ℝ) by push_cast; field_simp; ring,
      abs_div,abs_of_pos (by positivity : 0<((k+k:ℕ):ℝ))]
    have herror := div_le_div_of_nonneg_right (hadd k k hk hk) (by positivity : 0≤((k+k:ℕ):ℝ))
    apply herror.trans
    have hk₂ : ((k+k:ℕ):ℝ)=2^(j+1)*(n:ℝ) := by rw [← he]; push_cast; ring
    rw [hk₂]
    have hlogeq : Real.log (2*(2^(j+1)*(n:ℝ)))=Real.log (2*(n:ℝ))+(j+1:ℕ)*Real.log 2 := by
      rw [show 2*(2^(j+1)*(n:ℝ))=(2*(n:ℝ))*2^(j+1) by ring,
        Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have hlog2 : Real.log 2≤Real.log (2*(n:ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    have hlogbound : Real.log (2*(2^(j+1)*(n:ℝ)))≤((j:ℝ)+2)^2*Real.log (2*(n:ℝ)) := by
      rw [hlogeq]
      push_cast
      have hs : (j:ℝ)+2≤((j:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith [mul_le_mul_of_nonneg_left hlog2 (by positivity : 0≤(j:ℝ)+1),
        mul_le_mul_of_nonneg_right hs hlog.le]
    have hkpos : 0<(2:ℝ)^(j+1)*n := by positivity
    have hlogpos : 0≤Real.log (2*(2^(j+1)*(n:ℝ))) := by
      rw [hlogeq]; positivity
    have hroot : Real.sqrt (2^(j+1)*(n:ℝ)*Real.log (2*(2^(j+1)*(n:ℝ))))/
        (2^(j+1)*(n:ℝ)) ≤ b*d j := by
      have hr2 : r^2=1/2 := by dsimp [r]; rw [inv_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]; norm_num
      have hb2 : b^2=Real.log (2*(n:ℝ))/n := Real.sq_sqrt (by positivity)
      have hright : 0≤b*d j := by dsimp [b,d]; positivity
      apply le_of_sq_le_sq _ hright
      rw [div_pow,Real.sq_sqrt (mul_nonneg hkpos.le hlogpos),show (b*d j)^2=b^2*(d j)^2 by ring,hb2]
      have hd2 : (d j)^2=((j:ℝ)+2)^2*(r^2)^j := by
        dsimp [d]
        rw [mul_pow,← pow_mul, Nat.mul_comm j 2, pow_mul]
      rw [hd2,hr2]
      have he : ((2:ℝ)^(j+1)*n*Real.log (2*(2^(j+1)*(n:ℝ))))/(2^(j+1)*(n:ℝ))^2 =
          Real.log (2*(2^(j+1)*(n:ℝ)))/(2^(j+1)*(n:ℝ)) := by
        field_simp
      rw [he]
      have hh := div_le_div_of_nonneg_right hlogbound hkpos.le
      apply hh.trans
      rw [one_div,inv_pow,pow_succ]
      have hA : 0≤((j:ℝ)+2)^2*Real.log (2*(n:ℝ)) := by positivity
      have hdiv : ((j:ℝ)+2)^2*Real.log (2*(n:ℝ))/(2^j*2*(n:ℝ))≤
          ((j:ℝ)+2)^2*Real.log (2*(n:ℝ))/(2^j*(n:ℝ)) :=
        div_le_div_of_nonneg_left hA (by positivity) (by
          have hp : 0≤(2:ℝ)^j*(n:ℝ) := by positivity
          linarith)
      apply hdiv.trans_eq
      field_simp
    simpa [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hroot hC
  have hboundFinal := dist_le_tsum_of_dist_le_of_tendsto₀ _ hstep hsd' (hlim.comp hpow)
  simp only [Real.dist_eq,pow_zero,one_mul,tsum_mul_left] at hboundFinal
  change |meanRate a n-h|≤C*(∑' j, d j)*b
  convert hboundFinal using 1
  ring

end
end FiniteRange.Games
