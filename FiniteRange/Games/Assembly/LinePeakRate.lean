import FiniteRange.Games.Assembly.LinePeakConcentration
import FiniteRange.Games.Assembly.ExponentialRate

/-! L9. Set the truncation length to ceil(R^(1/12)), and test lengths
starting at floor(sqrt R). Even the conservative finite-color
concentration bound has exponent at least a positive multiple of
R^(1/12). The polynomial cost belongs to every strong logarithmic rate. -/
open ProbabilityTheory Filter MeasureTheory Set Real FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def linePeakGrowthBad (right : Bool) (F : Ω→ℤ→ℝ) (K A R : ℝ) (anchor : ℤ) : Set Ω :=
  {ω | ∃ x : ℤ, -A*R≤(x:ℝ) ∧ x≤anchor ∧
    K*(((anchor-x).toNat:ℝ)+max 1 (Real.sqrt R)) <
      leftIntervalSum (lineExcessPeak right (F ω)) (anchor-x).toNat (anchor-1)}

theorem line_peak_growth_rate (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {ρ r : ℝ} (hρ : 0≤ρ) (hr : 0≤r)
    (hdep : ∀ S T : Set ℤ, SeparatedBy (fun x y : ℤ => |((x-y:ℤ):ℝ)|) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (F : Ω→ℤ→ℝ) (hF : ∀ x, Measurable[restrictionSigma g (lineNeighborhood r x)] (fun ω => F ω x))
    {B C c : ℝ} (hB : 0<B) (hC : 0<C) (hc : 0<c)
    (hbound : ∀ᵐ ω ∂μ, ∀ x, |F ω x|≤B) (right : Bool)
    (htail : ∀ z : ℤ, ∀ n : ℕ, μ.real {ω | 0<lineExcessSum right (F ω) n z}≤C*Real.exp (-c*n)) :
    ∃ K₀ : ℝ, 0<K₀ ∧ ∀ (anchor : ℤ), 0≤anchor → ∀ A≥0, ∀ i : ℕ,
      LogTail (i+1) (fun R => μ.real (linePeakGrowthBad right F K₀ A R anchor)) := by
  obtain ⟨K₀,hK₀,hprob⟩ := line_peak_sum_probability g hg hρ hr hdep F hF hB hC hc hbound right htail
  refine ⟨K₀,hK₀,?_⟩
  intro anchor ha A hA i
  let P := A+(anchor:ℝ)+3
  let Q := ρ+2*r+7
  let d := min c (1/(16*Q^2*B^2))
  let C₀ := P*(C/(1-exp (-c)))+2*P*Q
  have ha' : 0≤(anchor:ℝ) := by exact_mod_cast ha
  have hP : 0<P := by dsimp [P]; positivity
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hden : 0<1-exp (-c) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hC₀ : 0<C₀ := by dsimp [C₀]; positivity
  have htail' : ∀ᶠ R : ℝ in atTop,
      μ.real (linePeakGrowthBad right F K₀ A R anchor)≤C₀*R^2*exp (-d*R^(1/12:ℝ)) := by
    filter_upwards [eventually_ge_atTop (4:ℝ)] with R hR
    have hR0 : 0<R := by linarith only [hR]
    let t := R^(1/12:ℝ)
    let L := ⌈t⌉₊
    let s := ⌊sqrt R⌋₊
    let N := ⌈(A+1)*R+(anchor:ℝ)+1⌉₊
    let K := ⌈ρ+1+2*(r+(L:ℝ))⌉₊
    have ht : 1≤t := one_le_rpow (by linarith only [hR]) (by norm_num)
    have htR : t≤R := by
      dsimp [t]
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hR]) (by norm_num : (1/12:ℝ)≤1)
    have ht6 : t^6=sqrt R := by
      dsimp [t]
      rw [← rpow_natCast,← rpow_mul hR0.le,Real.sqrt_eq_rpow]
      norm_num
    have hs0 : 2≤sqrt R := by
      rw [← Real.sqrt_sq (by norm_num : 0≤(2:ℝ))]
      exact Real.sqrt_le_sqrt (by linarith only [hR])
    have hslo : sqrt R/2≤(s:ℝ) := by
      have hh : sqrt R<(s:ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [hh,hs0]
    have hshi : (s:ℝ)≤sqrt R := Nat.floor_le (sqrt_nonneg _)
    have hs : 1≤s := by exact_mod_cast (show (1:ℝ)≤(s:ℝ) by linarith only [hslo,hs0])
    have hLlo : t≤(L:ℝ) := Nat.le_ceil _
    have hLhi : (L:ℝ)≤2*t := by have hh : (L:ℝ)<t+1 := Nat.ceil_lt_add_one (by linarith only [ht]); linarith only [hh,ht]
    have hL0 : 0<L := by exact_mod_cast (show 0<(L:ℝ) by linarith only [hLlo,ht])
    have hKlo : ρ+1+2*(r+(L:ℝ))≤(K:ℝ) := Nat.le_ceil _
    have hK0 : 0<K := by exact_mod_cast (show 0<(K:ℝ) by linarith only [hKlo,hρ,hr,Nat.cast_nonneg (α:=ℝ) L])
    have hKhi : (K:ℝ)≤Q*t := by
      have hh : (K:ℝ)<ρ+1+2*(r+(L:ℝ))+1 := Nat.ceil_lt_add_one (by positivity)
      have hh' := mul_le_mul_of_nonneg_left ht (show 0≤ρ+2*r+3 by positivity)
      dsimp [Q]
      nlinarith only [hh,hh',hLhi,ht]
    have hNlo : (A+1)*R+(anchor:ℝ)+1≤(N:ℝ) := Nat.le_ceil _
    have hNhi : (N:ℝ)+1≤P*R := by
      have hh : (N:ℝ)<(A+1)*R+(anchor:ℝ)+1+1 := Nat.ceil_lt_add_one (by positivity)
      dsimp [P]
      nlinarith only [hh,hR,ha',mul_nonneg ha' (show 0≤R-1 by linarith)]
    have hNfit : s≤N := by
      have hh : sqrt R≤R := by
        have he := sq_sqrt hR0.le
        nlinarith only [he,hs0]
      exact_mod_cast (show (s:ℝ)≤(N:ℝ) by nlinarith only [hshi,hh,hNlo,ha',mul_nonneg hA hR0.le])
    have hsub : linePeakGrowthBad right F K₀ A R anchor⊆
        {ω | ∃ n≤N, K₀*((n:ℝ)+s)<leftIntervalSum (lineExcessPeak right (F ω)) n (anchor-1)} := by
      rintro ω ⟨x,hx,hx',hbad⟩
      let n := (anchor-x).toNat
      have he : (n:ℤ)=anchor-x := Int.toNat_of_nonneg (sub_nonneg.mpr hx')
      have he' : (n:ℝ)=(anchor:ℝ)-(x:ℝ) := by exact_mod_cast he
      refine ⟨n,?_,?_⟩
      · exact_mod_cast (show (n:ℝ)≤(N:ℝ) by linarith only [he',hx,hNlo,hR0])
      · exact (mul_le_mul_of_nonneg_left
          (add_le_add (le_refl (n:ℝ)) (hshi.trans (le_max_right 1 (sqrt R)))) hK₀.le).trans_lt hbad
    have hfirst : (N:ℝ)*(C/(1-exp (-c))*exp (-c*L))≤
        P*(C/(1-exp (-c)))*R^2*exp (-d*t) := by
      have hcoef := hNhi
      have hR2 : R≤R^2 := by nlinarith only [hR]
      have hN' : (N:ℝ)≤P*R^2 := by nlinarith only [hcoef,mul_le_mul_of_nonneg_left hR2 hP.le]
      have he := exp_le_exp.mpr (show -c*(L:ℝ)≤ -d*t by
        have hh := mul_le_mul_of_nonneg_left hLlo hc.le
        have hh' := mul_le_mul_of_nonneg_right (show d ≤ c from min_le_left _ _) (zero_le_one.trans ht)
        linarith only [hh,hh'])
      calc
        _ ≤ (P*R^2)*(C/(1-exp (-c))*exp (-d*t)) :=
          mul_le_mul hN' (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity) (by positivity)
        _ = _ := by ring
    have hnum : d*t≤(s:ℝ)/(2*(K:ℝ)^2*(B*(L:ℝ))^2) := by
      have hKsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) K) hKhi 2
      have hLsq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) L) hLhi 2
      have hDL : 2*(K:ℝ)^2*(B*(L:ℝ))^2≤8*Q^2*B^2*t^4 := by
        have hh := mul_le_mul hKsq hLsq (by positivity : 0≤(L:ℝ)^2) (by positivity : 0≤(Q*t)^2)
        nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤2*B^2 by positivity)]
      have hdt : d*(16*Q^2*B^2)≤1 := by
        have hh := min_le_right c (1/(16*Q^2*B^2))
        exact (le_div_iff₀ (by positivity : 0<16*Q^2*B^2)).mp hh
      have ht5 : t^5≤t^6 := by
        exact pow_le_pow_right₀ ht (by decide : (5:ℕ) ≤ 6)
      apply (le_div_iff₀ (show 0<2*(K:ℝ)^2*(B*(L:ℝ))^2 by positivity)).mpr
      have h₁ := mul_le_mul_of_nonneg_left hDL (show 0≤d*t by positivity)
      have h₂ := mul_le_mul_of_nonneg_right hdt (show 0≤t^5/2 by positivity)
      rw [← ht6] at hslo
      nlinarith only [h₁,h₂,ht5,hslo]
    have hsecond : ((N:ℝ)+1)*(2*(K:ℝ))*exp (-(s:ℝ)/(2*(K:ℝ)^2*(B*L)^2))≤
        2*P*Q*R^2*exp (-d*t) := by
      have hK' := hKhi.trans (mul_le_mul_of_nonneg_left htR hQ.le)
      have hh := mul_le_mul hNhi (mul_le_mul_of_nonneg_left hK' (by norm_num : 0≤(2:ℝ)))
        (by positivity : 0≤2*(K:ℝ)) (by positivity : 0≤P*R)
      have he := exp_le_exp.mpr (show -(s:ℝ)/(2*(K:ℝ)^2*(B*L)^2) ≤ -d*t by rw [neg_div,neg_mul]; exact neg_le_neg hnum)
      have hprod := mul_le_mul hh he (exp_pos _).le (by positivity : 0≤P*R*(2*(Q*R)))
      exact hprod.trans_eq (by ring)
    have h := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (hprob (anchor-1) s L N K hs hNfit hL0 hK0 hKlo)
    exact h.trans ((add_le_add hfirst hsecond).trans_eq (by dsimp [C₀,t]; ring))
  have hbase : LogTail (i+1) (fun R : ℝ => exp (-d*R^(1/12:ℝ))) := by
    apply (TailKind.strong_iff i).mp
    apply stretched_strong tendsto_id i (C:=1) one_pos hd (by norm_num : 0<(1/12:ℝ))
    exact Eventually.of_forall fun R => by simp
  apply Rapid.mono (hbase.polynomial (Nat.succ_ne_zero i) (fun _ => (exp_pos _).le) hC₀ (by norm_num : 0≤(2:ℝ)))
  filter_upwards [htail',eventually_gt_atTop (0:ℝ)] with R hR hR0
  simpa only [rpow_two] using hR

end
end FiniteRange.Games
