import FiniteRange.Games.MeanComparison
import FiniteRange.Games.GaussianMaximum
import FiniteRange.Games.OrientedTail

/-! O1: the Gaussian finite-horizon deviations and polynomial cardinality
of the reachable ball imply the near-additivity of mean totals with
error of order sqrt(N log(2N)). -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem gaussian_mean_near_additive (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g) (p : Space d) (rule : Rule)
    (D : ℕ) (hD : ∀ i j, ‖embed (q i j)‖≤D) {M c : ℝ} (hM : 0≤M) (hc : 0<c)
    (hb : ∀ᵐ ω ∂μ, ∀ y i j, |g ω y i j-linearPotential p (q i j)|≤M)
    (htail : ∀ n : ℕ, 0<n → ∀ x : Site d, ∀ s≥0,
      μ.real {ω | s< |(sampleGame q g ω p).total rule n x-
        ∫ ω', (sampleGame q g ω' p).total rule n x ∂μ|}≤2*Real.exp (-c*s^2/n)) :
    ∃ C : ℝ, 0≤C ∧ ∀ n m : ℕ, 0<n → 0<m →
      |(∫ ω, (sampleGame q g ω p).total rule (n+m) 0 ∂μ)-
        (∫ ω, (sampleGame q g ω p).total rule n 0 ∂μ)-
        ∫ ω, (sampleGame q g ω p).total rule m 0 ∂μ|≤
        C*Real.sqrt ((n+m:ℕ)*Real.log (2*(n+m:ℕ))) := by
  classical
  let a := fun n => ∫ ω, (sampleGame q g ω p).total rule n 0 ∂μ
  let A := Real.sqrt ((d+2:ℝ)/c)
  let C₀ := ((2*D+1:ℕ):ℝ)^d
  let C := A+4*M*C₀/(Real.sqrt (Real.log 2))
  have hA : 0<A := Real.sqrt_pos_of_pos (by positivity)
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C,by dsimp [C,C₀]; positivity,?_⟩
  intro n m hn hm
  let N := (n+m:ℕ)
  have hN : 1≤N := by omega
  have hN' : (1:ℝ)≤N := by exact_mod_cast hN
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hmn : (m:ℝ)≤N := by exact_mod_cast Nat.le_add_left m n
  have hln : Real.log 2≤Real.log (2*N) := Real.log_le_log (by norm_num) (by nlinarith)
  have hln' : 0<Real.log (2*N) := hlog.trans_le hln
  let t := A*Real.sqrt (N*Real.log (2*N))
  have ht : 0≤t := by positivity
  have hsqr : t^2=((d:ℝ)+2)/c*(N*Real.log (2*N)) := by
    dsimp [t,A]
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hdec : Real.exp (-c*t^2/m)≤((N:ℝ)^d*N^2)⁻¹ := by
    have hden : -(c*t^2/m)≤ -(((d:ℝ)+2)*Real.log (N:ℝ)) := by
      rw [hsqr]
      have hlogN : Real.log (N:ℝ)≤Real.log (2*N) := Real.log_le_log (by linarith) (by linarith)
      have hlog₀ : 0≤Real.log (N:ℝ) := Real.log_nonneg hN'
      have hh : ((d:ℝ)+2)*Real.log (N:ℝ)≤c*(((d:ℝ)+2)/c*(N*Real.log (2*N)))/m := by
        apply (le_div_iff₀ hm').mpr
        have hh := mul_le_mul hlogN hmn (by linarith) hln'.le
        have he : c*(((d:ℝ)+2)/c*(N*Real.log (2*N)))=((d:ℝ)+2)*(N*Real.log (2*N)) := by
          field_simp
        rw [he]
        nlinarith [mul_le_mul_of_nonneg_left hh (by positivity : 0≤(d:ℝ)+2)]
      linarith
    rw [show -c*t^2/m=-(c*t^2/m) by ring]
    apply (Real.exp_le_exp.mpr hden).trans_eq
    rw [Real.exp_neg,add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by linarith : 0<(N:ℝ))]
    rw [show (2:ℝ)*Real.log (N:ℝ)=((2:ℕ):ℝ)*Real.log (N:ℝ) by norm_num,
      Real.exp_nat_mul,Real.exp_log (by linarith : 0<(N:ℝ))]
  let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
  let T := insert 0 S
  letI : Nonempty ↥T := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  let Y := fun (x : ↥T) ω => (sampleGame q g ω p).total rule m x-a m
  have hcard : (Fintype.card ↥T:ℝ)≤C₀*(N:ℝ)^d := by
    have h0 : (0:Site d)∈S := (latticeBall_finite (0:Site d) (D*n)).mem_toFinset.mpr (by simp; positivity)
    have he : T=S := Finset.insert_eq_of_mem h0
    rw [Fintype.card_coe,he]
    have hh := latticeBall_card_bound (0:Site d) D n
    change S.card≤(2*D*n+1)^d at hh
    have hh' : (S.card:ℝ)≤((2*D*n+1:ℕ):ℝ)^d := by exact_mod_cast hh
    apply hh'.trans
    dsimp [C₀]
    push_cast
    rw [← mul_pow]
    gcongr
    have hnn : (n:ℝ)≤N := by exact_mod_cast Nat.le_add_right n m
    nlinarith [mul_le_mul_of_nonneg_left hnn (show 0≤2*(D:ℝ) by positivity)]
  have hYm (x : ↥T) : Measurable (Y x) := (sample_evaluation_measurable q g hg p rule 1 1 m x).sub_const _
  have hmean (x : Site d) : (∫ ω, (sampleGame q g ω p).total rule m x ∂μ)=a m := by
    simpa [a,Game.total] using (evaluation_stationary μ q g hg hs p rule 1 1 m 0 x).integral_eq.symm
  have hBa : |a m|≤M*m := by
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => (sampleGame q g ω p).total rule m 0)
      (hb.mono fun ω h => by simpa [Real.norm_eq_abs] using (sampleGame q g ω p).total_bound rule h m 0)
    simpa [a,Real.norm_eq_abs] using h
  have hYb : ∀ᵐ ω ∂μ, ∀ k : ↥T, |Y k ω|≤2*M*m := by
    filter_upwards [hb] with ω hω k
    change |(sampleGame q g ω p).total rule m k-a m|≤_
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [(sampleGame q g ω p).total_bound rule hω m k,hBa])
  have hYt (k : ↥T) : μ.real {ω | t< |Y k ω|}≤2*((N:ℝ)^d*N^2)⁻¹ := by
    change μ.real {ω | t< |(sampleGame q g ω p).total rule m k-a m|}≤_
    rw [← hmean (k:Site d)]
    exact (htail m hm k t ht).trans (mul_le_mul_of_nonneg_left hdec (by norm_num))
  have hMax := finite_maximum_expectation Y hYm (L := 2*M*m) (by positivity) ht (by positivity) hYb hYt
  have hBlock := mean_block_comparison q g hg hs p rule D hD hM hb n m
  change |a (n+m)-a n-a m|≤∫ ω, finiteMax (fun k : ↥T => |Y k ω|) ∂μ at hBlock
  have hterm : 2*M*m*(Fintype.card ↥T:ℝ)*(2*((N:ℝ)^d*N^2)⁻¹)≤4*M*C₀ := by
    have h := mul_le_mul_of_nonneg_left hcard (show 0≤2*M*m by positivity)
    apply (mul_le_mul_of_nonneg_right h (by positivity : 0≤2*((N:ℝ)^d*N^2)⁻¹)).trans
    have hnpos : (0:ℝ)<N := by linarith
    have he : 2*M*m*(C₀*(N:ℝ)^d)*(2*((N:ℝ)^d*N^2)⁻¹)=4*M*C₀*(m/N^2) := by
      field_simp
      ring
    rw [he]
    have hratio : (m:ℝ)/N^2≤1 := (div_le_one (by positivity)).mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring)
  have hsqrt : Real.sqrt (Real.log 2)≤Real.sqrt (N*Real.log (2*N)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul_of_nonneg_right hN' hln'.le]
  have hconst : 4*M*C₀ ≤ (4*M*C₀/Real.sqrt (Real.log 2))*Real.sqrt (N*Real.log (2*N)) := by
    have hh := mul_le_mul_of_nonneg_left hsqrt (show 0≤4*M*C₀/Real.sqrt (Real.log 2) by positivity)
    exact (by field_simp : 4*M*C₀=(4*M*C₀/Real.sqrt (Real.log 2))*Real.sqrt (Real.log 2)).le.trans hh
  change |a (n+m)-a n-a m|≤C*Real.sqrt (N*Real.log (2*N))
  exact hBlock.trans (hMax.trans (by dsimp [C,t]; nlinarith [hterm,hconst]))

end
end FiniteRange.Games
