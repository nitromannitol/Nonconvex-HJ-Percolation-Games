import FiniteRange.Games.Assembly.LineExcessLaw
import FiniteRange.Games.Assembly.LinePeakRate
import FiniteRange.Games.Assembly.LineContactDecay

/-! L9. Negative mean for the genuine finite-range tie excess, then the
concentrated interval peaks and actual steep corrector. The growth
constant is fixed before the geometric window and the exponent. -/
open Filter Topology MeasureTheory ProbabilityTheory Set FiniteRange.Shared
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem line_tie_growth_from_mean
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {M C k₁ c : ℝ} (hM : 0≤M) (hC : 0≤C)
    {D : ℕ} {k : ℤ} (hk : 1≤k) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    {a : ℕ} (ha : 0<a) (hu : maxFirstMove q= -(a:ℤ)) (hv : minFirstMove q=(a:ℤ))
    {ρ : ℝ} (hρ : 0≤ρ)
    (hdep : ∀ S T : Set ℤ, SeparatedBy (fun x y : ℤ => |((x-y:ℤ):ℝ)|) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    {m : ℕ} (hm : 0<m) {b' : ℝ} (hb' : b'<c) (right : Bool)
    (Z : Ω→ℤ→ℝ) (hZ : ∀ ω, Z ω=lineExcess a m (fun x => fairTie q (g ω x))
      (if right then b' else k₁) right)
    (hlocal : ∀ x, Measurable[restrictionSigma g (lineNeighborhood (((m:ℝ)+1)*a) x)]
      (fun ω => Z ω x)) {B η : ℝ} (hB : 0<B) (hη : 0<η)
    (hXb : ∀ᵐ ω ∂μ, ∀ x, |Z ω x|≤B)
    (hmean : ∀ x, (∫ ω, Z ω x ∂μ)≤ -η) :
    ∃ C'≥(0:ℝ), ∀ ω₀>0, ∀ i : ℕ,
      LogTail (i+1) (fun R => μ.real {ω | ¬LineTieCorrection q (g ω) D k C C'
        (ω₀*R) (max 1 (Real.sqrt R)) c k₁}) := by
  let r := ((m:ℝ)+1)*a
  have hr : 0≤r := by dsimp [r]; positivity
  obtain ⟨C₁,c₁,hC₁,hc₁,hpositive⟩ :=
    line_negative_sum_tail g hg hρ hr hdep Z hlocal hB hXb
      hη hmean right
  have hfinite := lineExcessPeaks_finite Z hC₁ hc₁ right hpositive
  obtain ⟨K,hK,hgrowth⟩ := line_peak_growth_rate g hg hρ hr hdep
    Z hlocal hB hC₁ hc₁ hXb right hpositive
  let anchor := k+(D:ℤ)
  let Bψ := M*(∑ j∈Finset.range m, ((j:ℝ)+1)^2)/(m:ℝ)
  let C' := correctionGrowthConstant M Bψ K C anchor
  have hanchor : 0≤anchor := by dsimp [anchor]; omega
  have hanchor' : 0≤(anchor:ℝ) := by exact_mod_cast hanchor
  have hψ : 0≤Bψ := div_nonneg (mul_nonneg hM (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  have hC' : 0≤C' := add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC hanchor') zero_le_one)
    (mul_nonneg (by norm_num) hψ)) (mul_nonneg (add_nonneg (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hM) (mul_nonneg (by norm_num) hψ)) zero_le_one) hK.le)
        (add_nonneg hanchor' zero_le_one))) hK.le
  refine ⟨C',hC',?_⟩
  intro ω₀ hω i
  apply Rapid.mono (hgrowth anchor hanchor (2*ω₀) (by positivity) i)
  apply Eventually.of_forall
  intro R
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hfinite,hpay] with ω hfin hp hbad
  by_contra! hno
  apply hbad
  have hsum : ∀ x : ℤ, -(2*(ω₀*R))≤(x:ℝ) → x≤k+(D:ℤ) →
      leftIntervalSum (lineExcessPeak right (Z ω)) (k+(D:ℤ)-x).toNat (k+(D:ℤ)-1)≤
        K*(((k+(D:ℤ)-x).toNat:ℝ)+max 1 (Real.sqrt R)) := by
    intro x hx hx'
    apply le_of_not_gt
    intro hh
    apply hno
    exact ⟨x,by linarith only [hx],hx',hh⟩
  exact line_tie_correction_from_excess q (g ω) hk hM hC hK.le hb'
    (le_max_left 1 _) hp ha hm hu hv right (Z ω) (hZ ω) hfin hsum

theorem line_tie_correction_rate
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {M C k₁ c : ℝ} (hM : 0≤M) (hC : 0≤C) (hkc : k₁<c)
    {D : ℕ} {k : ℤ} (hk : 1≤k) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    {a : ℕ} (ha : 0<a) (hu : maxFirstMove q= -(a:ℤ)) (hv : minFirstMove q=(a:ℤ))
    {ρ : ℝ} (hρ : 0≤ρ)
    (hdep : ∀ S T : Set ℤ, SeparatedBy (fun x y : ℤ => |((x-y:ℤ):ℝ)|) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (T : Ω≃ᵐΩ) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (shift : ℤ→Ω→Ω) (hpres : ∀ j, MeasurePreserving (shift j) μ μ)
    (hpos : ∀ n : ℕ, T^[n]=shift ((n:ℤ)*(a:ℤ)))
    (hneg : ∀ n : ℕ, T.symm^[n]=shift (-((n:ℤ)*(a:ℤ))))
    (hstat : ∀ᵐ ω ∂μ, ∀ j x i l, g (shift j ω) x i l=g ω (x+j) i l) :
    ∃ C'≥(0:ℝ), ∀ ω₀>0, ∀ i : ℕ,
      LogTail (i+1) (fun R => μ.real {ω | ¬LineTieCorrection q (g ω) D k C C'
        (ω₀*R) (max 1 (Real.sqrt R)) c k₁}) := by
  let A := fun ω x => fairTie q (g ω x)
  have hAmeas (x : ℤ) : Measurable (fun ω => A ω x) :=
    (measurable_fairTie q).comp ((measurable_pi_apply x).comp hg)
  have hAbound : ∀ᵐ ω ∂μ, ∀ x, |A ω x|≤M :=
    hpay.mono fun _ hw x => fairTie_abs_le q _ (hw x)
  have hAi (x : ℤ) : Integrable (fun ω => A ω x) μ := by
    apply (integrable_const M).mono' (hAmeas x).aestronglyMeasurable
    exact hAbound.mono fun _ hw => by rw [Real.norm_eq_abs]; exact hw x
  have hstatA : ∀ᵐ ω ∂μ, ∀ j x, A (shift j ω) x=A ω (x+j) := by
    filter_upwards [hstat] with ω hw j x
    dsimp [A]
    congr 1
    funext i l
    exact hw j x i l
  have hstatT : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ x,
      A (T^[n] ω) x=A ω (x+(n:ℤ)*(a:ℤ)) ∧
      A (T.symm^[n] ω) x=A ω (x-(n:ℤ)*(a:ℤ)) := by
    filter_upwards [hstatA] with ω hw n x
    rw [hpos,hneg,sub_eq_add_neg]
    exact ⟨hw _ _,hw _ _⟩
  let μ₀ := ∫ ω,A ω 0 ∂μ
  have hAmean (x : ℤ) : (∫ ω,A ω x ∂μ)=μ₀ :=
    stationary_scalar_integral shift hpres A hAmeas hstatA x
  have hbar : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun m : ℕ => lineAverage (a:ℤ) (A ω) m x) atTop (𝓝 μ₀) := by
    filter_upwards [lineAverage_ergodic T hT hX6 (a:ℤ) A hAi hstatT] with ω hw x
    rw [← hAmean x]
    exact hw x
  let b := (k₁+c)/2
  let b' := (b+c)/2
  have hkb : k₁<b := by dsimp [b]; linarith only [hkc]
  have hbc : b<c := by dsimp [b]; linarith only [hkc]
  have hbb' : b<b' := by dsimp [b']; linarith only [hbc]
  have hb' : b'<c := by dsimp [b']; linarith only [hbc]
  let right : Bool := decide (μ₀≤b)
  let drift := if right then b' else k₁
  let v := if right then 2*(μ₀-drift)/(a:ℝ)^2 else 2*(drift-μ₀)/(a:ℝ)^2
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hvneg : v<0 := by
    dsimp [v,drift,right]
    by_cases h : μ₀≤b
    · simp only [h,decide_true,if_true]
      exact div_neg_of_neg_of_pos (by linarith only [h,hbb']) (sq_pos_of_pos ha')
    · simp only [h,decide_false,Bool.false_eq_true,if_false]
      exact div_neg_of_neg_of_pos (by linarith only [lt_of_not_ge h,hkb]) (sq_pos_of_pos ha')
  let X := fun m ω => lineExcess a m (A ω) drift right
  let B := 2*(M+|drift|)/(a:ℝ)^2+1
  have hB : 0<B := by dsimp [B]; positivity
  have hXlocal (m : ℕ) (x : ℤ) :
      Measurable[restrictionSigma g (lineNeighborhood (((m:ℝ)+1)*a) x)] (fun ω => X m ω x) :=
    lineExcess_measurable_local q g a m drift right x
  have hXmeas (m : ℕ) (x : ℤ) : Measurable (fun ω => X m ω x) :=
    (hXlocal m x).mono (restrictionSigma_le g hg _) le_rfl
  have hXbound : ∀ᵐ ω ∂μ, ∀ m x, |X m ω x|≤B := by
    filter_upwards [hAbound] with ω hw m x
    exact (lineExcess_abs_bound a m (A ω) hM hw drift right x).trans (by dsimp [B]; linarith)
  have hXstat (m : ℕ) : ∀ᵐ ω ∂μ, ∀ j x, X m (shift j ω) x=X m ω (x+j) := by
    filter_upwards [hstatA] with ω hw j x
    dsimp [X,lineExcess,lineAverage]
    congr 1
    funext i
    simp only [hw]
    have h₁ (l : ℕ) : x+(i.val:ℤ)-(a:ℤ)-((l:ℤ)+1)*(a:ℤ)+j=
        x+j+(i.val:ℤ)-(a:ℤ)-((l:ℤ)+1)*(a:ℤ) := by ring
    have h₂ (l : ℕ) : x+(i.val:ℤ)-(a:ℤ)+((l:ℤ)+1)*(a:ℤ)+j=
        x+j+(i.val:ℤ)-(a:ℤ)+((l:ℤ)+1)*(a:ℤ) := by ring
    simp only [h₁,h₂]
  have hXlim : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => X m ω 0) atTop (𝓝 v) := by
    filter_upwards [hbar] with ω hw
    exact lineExcess_tendsto a (fun m x => lineAverage (a:ℤ) (A ω) m x) μ₀ drift right 0 hw
  have hμX : Tendsto (fun m : ℕ => ∫ ω, X m ω 0 ∂μ) atTop (𝓝 v) := by
    have ht := tendsto_integral_of_dominated_convergence (fun _ : Ω => B)
      (fun m => (hXmeas m 0).aestronglyMeasurable) (integrable_const _)
      (fun m => hXbound.mono fun _ hw => by rw [Real.norm_eq_abs]; exact hw m 0) hXlim
    simpa only [integral_const,probReal_univ,one_smul] using ht
  obtain ⟨m,hm,hnegmean⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hμX.eventually (gt_mem_nhds (show v<v/2 by linarith only [hvneg])))).exists
  have hmean (x : ℤ) : (∫ ω, X m ω x ∂μ)≤ -( -v/2) := by
    rw [stationary_scalar_integral shift hpres (X m) (hXmeas m) (hXstat m) x]
    linarith only [hnegmean]
  exact line_tie_growth_from_mean q g hg hM hC hk hpay ha hu hv hρ hdep hm hb' right
    (X m) (fun _ => rfl) (hXlocal m) hB (show 0< -v/2 by linarith only [hvneg])
    (hXbound.mono fun _ hw x => hw m x) hmean

/-- Interface to the checked line contact recursion under its metric
finite-range hypothesis. The same constant works at all exponents. -/
theorem line_tie_correction_tail
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {M C k₁ c : ℝ} (hM : 0≤M) (hC : 0≤C) (hkc : k₁<c)
    {D : ℕ} {k : ℤ} (hk : 1≤k) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    {a : ℕ} (ha : 0<a) (hu : maxFirstMove q= -(a:ℤ)) (hv : minFirstMove q=(a:ℤ))
    (hdep : FiniteRangeDependence dist μ g)
    (T : Ω≃ᵐΩ) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (shift : ℤ→Ω→Ω) (hpres : ∀ j, MeasurePreserving (shift j) μ μ)
    (hpos : ∀ n : ℕ, T^[n]=shift ((n:ℤ)*(a:ℤ)))
    (hneg : ∀ n : ℕ, T.symm^[n]=shift (-((n:ℤ)*(a:ℤ))))
    (hstat : ∀ᵐ ω ∂μ, ∀ j x i l, g (shift j ω) x i l=g ω (x+j) i l)
    (i : ℕ) : LineCorrectionTail μ q g D k C c k₁ (i+1) := by
  obtain ⟨ρ,hρ,hdep⟩ := hdep
  have hd : ∀ x y : ℤ, |((x-y:ℤ):ℝ)|=dist x y := by
    intro x y
    rw [dist_comm,line_distance]
  obtain ⟨C',hC',ht⟩ := line_tie_correction_rate q g hg hM hC hkc
    (D:=D) hk hpay ha hu hv hρ (fun S T hs => hdep S T (by simpa only [hd] using hs))
    T hT hX6 shift hpres hpos hneg hstat
  exact ⟨C',hC',fun w hw => ht w hw i⟩

end
end FiniteRange.Games
