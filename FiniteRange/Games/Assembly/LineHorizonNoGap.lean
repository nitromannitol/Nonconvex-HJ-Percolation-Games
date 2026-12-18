import FiniteRange.Games.Assembly.LineHorizonRoots
import FiniteRange.Games.Assembly.LineExtremeEvents
import FiniteRange.Games.Assembly.LineMarkedApplication

/-! L5. A gap in the actual normalized horizon totals forces marked
troughs and reflected peaks. The same one-sided all-age cost persists
under extrema, and the marked profiles contradict the preceding-age
Bellman comparison. -/
open Filter Topology MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem stationary_line_horizon_no_gap
    (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ) (hU : Ergodic U μ)
    (shift : ℤ→Ω→Ω) (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hneg : ∀ n : ℕ, shift (-(n:ℤ))=T.symm^[n]) (hX6 : X6Pointwise μ)
    (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J) (rule : Rule) (K : Ω→ℤ→ℝ)
    {a η M : ℝ} (hη : 0<η) (hM : 0≤M) {m : ℤ} (hm : 0<m)
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m))
    (hUneg : ∀ n : ℕ, U.symm^[n]=shift (-((n:ℤ)*m)))
    {D : ℕ} (hD : 1≤D) (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (hg : Measurable g) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (hstatG : ∀ᵐ ω ∂μ, ∀ k x i j, g (shift k ω) x i j=g ω (x+k) i j)
    (hstatK : ∀ᵐ ω ∂μ, ∀ k x, K (shift k ω) x=K ω (x+k))
    (hKi : ∀ x, Integrable (fun ω => K ω x) μ)
    (hK : ∀ᵐ ω ∂μ, ∀ x, 0≤K ω x)
    (hcost : ∀ᵐ ω ∂μ, ∀ n x, (latticeGame q (g ω)).total rule n x≤
      (latticeGame q (g ω)).total rule n (x+m)+K ω x)
    (hlow : ∀ᵐ ω ∂μ, LineFrequentLow
      (lineAgeFamily (fun n ω => (latticeGame q (g ω)).total rule n)) (a-5*η) ω)
    (hhigh : ∀ᵐ ω ∂μ, LineFrequentLow
      (fun θ ω x => -lineAgeFamily (fun n ω => (latticeGame q (g ω)).total rule n) θ ω x)
        (-a-5*η) ω) : False := by
  let G := fun ω => latticeGame q (g ω)
  let F := fun n ω => (G ω).total rule n
  let Q := fun n ω => (G ω).troughProfile rule (a-2*η) n
  let P := fun n ω => (G ω).peakProfile rule (a+2*η) n
  let Pr := fun n ω x => -P n ω (-x)
  let Kr := fun ω x => K ω (-x-m)
  let Sr := fun k : ℤ => shift (-k)
  let ε := η/(16*(D:ℝ))
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hgain : 4*(2*ε)*(D:ℝ)<4*η := by
    have he : 4*(2*ε)*(D:ℝ)=η/2 := by dsimp [ε]; field_simp; norm_num
    linarith only [he,hη]
  obtain ⟨_,hmesQ,hstatQ,hboundQ⟩ := line_extrema_laws q g rule shift (c:=a-2*η) hM hg hpay hstatG
  obtain ⟨hmesP,_,hstatP,hboundP⟩ := line_extrema_laws q g rule shift (c:=a+2*η) hM hg hpay hstatG
  have hcostQ : ∀ᵐ ω ∂μ, ∀ n x, Q n ω x-Q n ω (x+m)≤K ω x := by
    filter_upwards [hcost] with ω hw n x
    have hh := ((G ω).profile_cost rule (a-2*η) n x (x+m) (K ω x) (fun i _ => hw i x)).2
    dsimp [Q]
    linarith only [hh]
  have hcostPr : ∀ᵐ ω ∂μ, ∀ n x, Pr n ω x-Pr n ω (x+m)≤Kr ω x := by
    filter_upwards [hcost] with ω hw n x
    have hp (y : ℤ) := ((G ω).profile_cost rule (a+2*η) n y (y+m) (K ω y) (fun i _ => hw i y)).1
    have hh := reflected_line_cost (P n ω) (K ω) m hp x
    dsimp [Pr,Kr]
    linarith only [hh]
  have hgL : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ),
      0<θ ∧ (θ:ℝ)<t ∧ |(r:ℝ)|≤C/(θ:ℝ) ∧
      (θ:ℝ)*lineAgeFamily Q θ ω r< -3*η := by
    filter_upwards [hlow] with ω hw
    obtain ⟨C,hC,hgap⟩ := lineFrequentLow_gap (lineAgeFamily F) _ ω hw
    refine ⟨C,hC,fun t ht => ?_⟩
    obtain ⟨θ,r,hθ,hθ',hr,hval⟩ := hgap t ht
    have hn : 0<(lineAge θ:ℝ) := by exact_mod_cast lineAge_pos hθ
    rw [lineAgeFamily_normalized F hθ] at hval
    refine ⟨θ,r,hθ,hθ',hr,?_⟩
    rw [lineAgeFamily_normalized Q hθ]
    apply (div_lt_iff₀ hn).mpr
    have he : Q (lineAge θ) ω r≤F (lineAge θ) ω r-(a-2*η)*(lineAge θ:ℝ) :=
      finiteMin_le _ (Fin.last (lineAge θ))
    have hh := (div_lt_iff₀ hn).mp hval
    linarith only [he,hh]
  have hgH : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ),
      0<θ ∧ (θ:ℝ)<t ∧ |(r:ℝ)|≤C/(θ:ℝ) ∧
      (θ:ℝ)*lineAgeFamily Pr θ ω r< -3*η := by
    filter_upwards [hhigh] with ω hw
    obtain ⟨C,hC,hgap⟩ := lineFrequentLow_gap (fun θ ω x => -lineAgeFamily F θ ω x) _ ω hw
    refine ⟨C,hC,fun t ht => ?_⟩
    obtain ⟨θ,r,hθ,hθ',hr,hval⟩ := hgap t ht
    have hn : 0<(lineAge θ:ℝ) := by exact_mod_cast lineAge_pos hθ
    change (θ:ℝ)*(-lineAgeFamily F θ ω r)<_ at hval
    rw [mul_neg,lineAgeFamily_normalized F hθ,← neg_div] at hval
    refine ⟨θ,-r,hθ,hθ',by simpa only [Int.cast_neg,abs_neg] using hr,?_⟩
    rw [lineAgeFamily_normalized Pr hθ]
    apply (div_lt_iff₀ hn).mpr
    have he : F (lineAge θ) ω r-(a+2*η)*(lineAge θ:ℝ)≤P (lineAge θ) ω r :=
      le_finiteMax (fun j : Fin (lineAge θ+1) => F j.val ω r-(a+2*η)*j.val) (Fin.last (lineAge θ))
    have hh := (div_lt_iff₀ hn).mp hval
    dsimp [Pr]
    rw [neg_neg]
    linarith only [he,hh]
  have hstatPr : ∀ᵐ ω ∂μ, ∀ n k x, Pr n (Sr k ω) x=Pr n ω (x+k) := by
    filter_upwards [hstatP] with ω hw n k x
    dsimp [Pr,Sr,P]
    rw [(hw n (-k) (-x)).1,show -x+-k=-(x+k) by ring]
  have hstatKr : ∀ᵐ ω ∂μ, ∀ k x, Kr (Sr k ω) x=Kr ω (x+k) := by
    filter_upwards [hstatK] with ω hw k x
    dsimp [Kr,Sr]
    rw [hw (-k) (-x-m),show -x-m+-k=-(x+k)-m by ring]
  have hKr : ∀ᵐ ω ∂μ, ∀ x, 0≤Kr ω x := hK.mono fun _ hw x => hw (-x-m)
  have hKiR : Integrable (fun ω => Kr ω (-m)) μ := by simpa only [Kr,neg_neg,sub_self] using hKi 0
  have hpR : ∀ n : ℕ, Sr (n:ℤ)=T.symm^[n] := hneg
  have hnR : ∀ n : ℕ, Sr (-(n:ℤ))=T.symm.symm^[n] := by
    intro n
    simpa only [Sr,neg_neg,MeasurableEquiv.symm_symm] using hpos n
  have hQroots := line_horizon_roots T U hT hU shift hpos hneg hX6 Q K hη hε
    (add_nonneg hM (abs_nonneg (a-2*η))) hm hUpos hmesQ
    (hstatQ.mono fun _ hw n k x => (hw n k x).2)
    (hboundQ.mono fun _ hw n x => (hw n x).2)
    hstatK (hKi (-m)) hK hcostQ hgL
  have hProots := line_horizon_roots T.symm U.symm (hT.symm T) hU.symm Sr hpR hnR hX6 Pr Kr hη hε
    (add_nonneg hM (abs_nonneg (a+2*η))) hm hUneg
    (fun n x => (hmesP n (-x)).neg) hstatPr
    (hboundP.mono fun _ hw n x => by simpa only [Pr,abs_neg] using (hw n (-x)).1)
    hstatKr hKiR hKr hcostPr hgH
  obtain ⟨ω,hQ,hP,hpay,hK,hcost⟩ := (hQroots.and (hProots.and (hpay.and (hK.and hcost)))).exists
  obtain ⟨kL,L,hL,hL0,hLpay,hLroot⟩ := hQ
  obtain ⟨kH,N,hN,hN0,hNpay,hNroot⟩ := hP
  apply lattice_horizon_marked_contradiction q (g ω) rule hM hpay hmove hη
    (by positivity : 0<2*ε) hgain hm (K ω) hK N L hN hL hN0 hL0 hcost kL kH hLpay hLroot
  · intro i
    have hh := hNpay i
    dsimp [Pr] at hh
    linarith only [hh]
  · intro i z hz
    have hh := hNroot i (-z) (by omega)
    dsimp [Pr] at hh
    push_cast at hh
    rw [neg_neg z] at hh
    linarith only [hh]

end
end FiniteRange.Games
