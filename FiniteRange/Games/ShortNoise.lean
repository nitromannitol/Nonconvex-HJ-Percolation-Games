import FiniteRange.Games.PolicyNoise
import FiniteRange.Games.ShortPotential
import FiniteRange.Games.OrientedTail
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! L7: fourth-root block lengths make public-coin errors sublinear
almost surely, against each fixed observed-history opponent. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

theorem shortNoise_ae (max : MaxPolicy I J) (min : MinPolicy I J) (x : X) {M h : ℝ}
    (hM : 0≤M) (hh : |h|≤M) (hpay : ∀ x i j, |G.reward x i j|≤M) :
    ∀ᵐ ω ∂fairCoinLaw, ∀ ε>0, ∃ N : ℕ, ∀ n≥N,
      |∑ k∈Finset.range n, G.playNoise max min x (G.shortPotential .fair h) k ω|≤ε*n := by
  let F := G.shortPotential .fair h
  let B : ℕ→ℝ := fun t => 2*M*shortBlockLength t
  have hB (t : ℕ) : 0≤B t := by dsimp [B]; positivity
  have hF : ∀ t y, |F t y|≤B t := G.shortPotential_bound .fair hM hh hpay
  let K := 6*M+1
  have hK : 0<K := by dsimp [K]; linarith
  let L (n : ℕ) := K*shortBlockLength n
  have hL (n : ℕ) : 0<L n := mul_pos hK (by exact_mod_cast shortBlockLength_pos n)
  have hbound (n k : ℕ) (hk : k<n) : 2*(M+B (k+1))≤L n := by
    have hb : (shortBlockLength (k+1):ℝ)≤shortBlockLength n := by exact_mod_cast shortBlockLength_mono (show k+1≤n by omega)
    have hpos : (1:ℝ)≤shortBlockLength n := by exact_mod_cast shortBlockLength_pos n
    dsimp [B,L,K]
    nlinarith [mul_le_mul_of_nonneg_left hb hM,mul_le_mul_of_nonneg_left hpos hM]
  have hsq (n : ℕ) (hn : 0<n) : (L n)^2≤2*K^2*Real.sqrt n := by
    have hb : (shortBlockLength n:ℝ)^4≤(n:ℝ)+1 := by exact_mod_cast (shortBlockLength_bounds n).1
    have ht : (shortBlockLength n:ℝ)^2≤Real.sqrt ((n:ℝ)+1) := by
      have h := Real.sqrt_le_sqrt hb
      rw [show (shortBlockLength n:ℝ)^4=((shortBlockLength n:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at h
      exact h
    have h1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hrt : Real.sqrt ((n:ℝ)+1)≤2*Real.sqrt n := by
      have h := Real.sqrt_le_sqrt (show (n:ℝ)+1≤4*n by linarith)
      rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ))] at h
      norm_num at h
      exact h
    dsimp [L]
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (ht.trans hrt) (sq_nonneg K)).trans_eq (by ring)
  have hgood (j : ℕ) : ∀ᵐ ω ∂fairCoinLaw, ∃ N : ℕ, ∀ n≥N,
      |∑ k∈Finset.range n, G.playNoise max min x F k ω|≤(1/((j+1:ℕ):ℝ))*n := by
    let ε : ℝ := 1/((j+1:ℕ):ℝ)
    have hε : 0<ε := by dsimp [ε]; positivity
    let c := ε^2/(4*K^2)
    have hc : 0<c := by dsimp [c]; positivity
    let E (n : ℕ) := {ω | ε*n< |∑ k∈Finset.range n, G.playNoise max min x F k ω|}
    have htail (n : ℕ) (hn : 0<n) : fairCoinLaw.real (E n)≤2*Real.exp (-c*Real.sqrt n) := by
      have hmgf := G.playNoise_subGaussian max min x F hM hpay B hB hF n (hL n) (hbound n)
      have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      have hLn := hL n
      have hv : 0<(⟨(n:ℝ)*(L n)^2,by positivity⟩:ℝ≥0) := by change 0<(n:ℝ)*(L n)^2; positivity
      have ht := subGaussian_gaussian_tail hv hmgf (show 0≤ε*n by positivity)
      apply ht.trans
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      change -(ε*n)^2/(2*((n:ℝ)*(L n)^2))≤ -c*Real.sqrt n
      have hroot : Real.sqrt n^2=(n:ℝ) := Real.sq_sqrt hn'.le
      have hrootpos : 0<Real.sqrt n := Real.sqrt_pos_of_pos hn'
      have hmul := mul_le_mul_of_nonneg_left (hsq n hn) (show 0≤2*(n:ℝ)*c*Real.sqrt n by positivity)
      have he : 2*(n:ℝ)*c*Real.sqrt n*(2*K^2*Real.sqrt n)=(ε*n)^2 := by
        dsimp [c]
        field_simp
        nlinarith only [hroot]
      rw [he] at hmul
      have hh : c*Real.sqrt n≤(ε*n)^2/(2*((n:ℝ)*(L n)^2)) :=
        (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hmul])
      rw [neg_div]
      rw [show -c*Real.sqrt n=-(c*Real.sqrt n) by ring]
      exact neg_le_neg hh
    have hmajor (n : ℕ) (hn : 0<n) : 2*Real.exp (-c*Real.sqrt n)≤48/c^4*(1/(n:ℝ)^2) := by
      have hn' : 0<(n:ℝ) := by exact_mod_cast hn
      have ht := Real.pow_div_factorial_le_exp (x := c*Real.sqrt n) (by positivity) 4
      have he : (c*Real.sqrt n)^4/((Nat.factorial 4:ℕ):ℝ)=c^4*(n:ℝ)^2/24 := by
        rw [mul_pow,show Real.sqrt (n:ℝ)^4=(n:ℝ)^2 by rw [show 4=2*2 by norm_num,pow_mul,Real.sq_sqrt hn'.le]]
        norm_num
      rw [he] at ht
      rw [show -c*Real.sqrt n=-(c*Real.sqrt n) by ring,Real.exp_neg]
      have h := (inv_le_inv₀ (Real.exp_pos _) (by positivity : 0<c^4*(n:ℝ)^2/24)).mpr ht
      apply (mul_le_mul_of_nonneg_left h (by norm_num : 0≤(2:ℝ))).trans_eq
      field_simp <;> norm_num
    have hs : Summable (fun n : ℕ => 48/c^4*(1/(n:ℝ)^2)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))).mul_left _
    have hsum : Summable (fun n => fairCoinLaw.real (E n)) := Summable.of_norm_bounded_eventually_nat hs (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (htail n hn).trans (hmajor n hn))
    have hfinite : (∑' n, fairCoinLaw (E n))≠∞ := by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hsum.tsum_ofReal_ne_top
    filter_upwards [ae_eventually_notMem hfinite] with ω hω
    obtain ⟨N,hN⟩ := eventually_atTop.mp hω
    exact ⟨N,fun n hn => le_of_not_gt (fun hb => hN n hn hb)⟩
  filter_upwards [ae_all_iff.mpr hgood] with ω hω ε hε
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ε)
  obtain ⟨N,hN⟩ := hω j
  refine ⟨N,fun n hn => (hN n hn).trans ?_⟩
  have hε' : 1/((j+1:ℕ):ℝ)≤ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_lt_iff₀ hε).mp hj
    push_cast
    nlinarith
  exact mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg _)

end Game
end
end FiniteRange.Games
