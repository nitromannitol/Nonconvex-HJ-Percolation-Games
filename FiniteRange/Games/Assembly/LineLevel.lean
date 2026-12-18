import FiniteRange.Games.Assembly.LineExtremeEvents

/-! L2/L6. Countably many invariant frequent-value tests identify a
deterministic limit. The two-sided no-gap result yields uniform
convergence of the normalized rational-rate profiles on every
proportional interval on one event. -/
open Filter Topology Set MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def LineRationalConverges (F : ℚ→Ω→ℤ→ℝ) (h : ℝ) (ω : Ω) :=
  ∀ A≥0, ∀ ε>0, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
    ∀ x : ℤ, |(x:ℝ)|≤A/(θ:ℝ) → |(θ:ℝ)*F θ ω x-h|≤ε

omit [MeasurableSpace Ω] in
theorem no_frequent_low (F : ℚ→Ω→ℤ→ℝ) (a : ℝ) (ω : Ω)
    (h : ¬LineFrequentLow F a ω) (C : ℕ) :
    ∃ N : ℕ, ∀ θ : ℚ, 0<θ → (θ:ℝ)<1/((N:ℝ)+1) →
      ∀ x : ℤ, |(x:ℝ)|≤(C:ℝ)/(θ:ℝ) → a≤(θ:ℝ)*F θ ω x := by
  classical
  by_contra hh
  apply h
  refine ⟨C,fun N => ?_⟩
  by_contra hn
  apply hh
  exact ⟨N,fun θ hθ hθ' x hx => le_of_not_gt fun hy => hn ⟨θ,x,hθ,hθ',hx,hy⟩⟩

theorem line_deterministic_level
    (T : Ω→Ω) (hT : Ergodic T μ) (k : ℤ)
    (F : ℚ→Ω→ℤ→ℝ) {M : ℝ} (_hM : 0≤M)
    (hmes : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => F θ ω x) μ)
    (hstat : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, F θ (T ω) x=F θ ω (x+k))
    (hbound : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*F θ ω x|≤M)
    (hgap : ∀ l u : ℝ, l<u →
      (∀ᵐ ω ∂μ, LineFrequentLow F l ω) →
      (∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω x => -F θ ω x) (-u) ω) → False) :
    ∃ h : ℝ, |h|≤M ∧ ∀ᵐ ω ∂μ, LineRationalConverges F h ω := by
  let L := {a | ∀ᵐ ω ∂μ, LineFrequentLow F a ω}
  have hL (a : ℝ) (ha : M<a) : a∈L := by
    filter_upwards [hbound] with ω hw
    refine ⟨0,fun N => ?_⟩
    obtain ⟨θ,hθ,hθ'⟩ := exists_rat_btwn (show (0:ℝ)<1/((N:ℝ)+1) by positivity)
    have hθ0 : 0<θ := by exact_mod_cast hθ
    refine ⟨θ,0,hθ0,hθ',?_,(abs_le.mp (hw θ hθ0 0)).2.trans_lt ha⟩
    simp
  have hLne : L.Nonempty := ⟨M+1,hL _ (by linarith)⟩
  have hLbdd : BddBelow L := by
    refine ⟨-M,fun a ha => ?_⟩
    obtain ⟨ω,hω,hw⟩ := ((show ∀ᵐ ω ∂μ, LineFrequentLow F a ω from ha).and hbound).exists
    obtain ⟨C,hC⟩ := hω
    obtain ⟨θ,x,hθ,_,_,hval⟩ := hC 0
    exact (abs_le.mp (hw θ hθ x)).1.trans hval.le
  let h := sInf L
  have hhlo : -M≤h := le_csInf hLne (fun a ha => by
    obtain ⟨ω,hω,hw⟩ := ((show ∀ᵐ ω ∂μ, LineFrequentLow F a ω from ha).and hbound).exists
    obtain ⟨C,hC⟩ := hω
    obtain ⟨θ,x,hθ,_,_,hval⟩ := hC 0
    exact (abs_le.mp (hw θ hθ x)).1.trans hval.le)
  have hhhi : h≤M := by
    by_contra! hn
    obtain ⟨a,ha,ha'⟩ := exists_between hn
    exact ha'.not_ge (csInf_le hLbdd (hL a ha))
  have hlow (a : ℚ) : ∀ᵐ ω ∂μ, (a:ℝ)<h → ¬LineFrequentLow F a ω := by
    by_cases ha : (a:ℝ)<h
    · have hn : ¬0<μ {ω | LineFrequentLow F a ω} := by
        intro hp
        have hh := lineFrequentLow_full F T hT k hmes hstat a hp
        exact ha.not_ge (csInf_le hLbdd hh)
      have hz : μ {ω | LineFrequentLow F a ω}=0 := le_antisymm (le_of_not_gt hn) bot_le
      have hnot : ∀ᵐ ω ∂μ, ¬LineFrequentLow F a ω := by rw [ae_iff]; simpa only [not_not] using hz
      exact hnot.mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ h => (ha h).elim
  let Fr := fun θ ω x => -F θ ω x
  have hmesR : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => Fr θ ω x) μ :=
    fun θ hθ x => (hmes θ hθ x).neg
  have hstatR : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, Fr θ (T ω) x=Fr θ ω (x+k) := by
    filter_upwards [hstat] with ω hw θ hθ x
    dsimp [Fr]
    rw [hw θ hθ x]
  have hhigh (a : ℚ) : ∀ᵐ ω ∂μ, h<(a:ℝ) → ¬LineFrequentLow Fr (-a) ω := by
    by_cases ha : h<(a:ℝ)
    · obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt hLne ha
      have hn : ¬0<μ {ω | LineFrequentLow Fr (-(a:ℝ)) ω} := by
        intro hp
        have hh := lineFrequentLow_full Fr T hT k hmesR hstatR (-(a:ℝ)) hp
        exact hgap b a hba hb hh
      have hz : μ {ω | LineFrequentLow Fr (-(a:ℝ)) ω}=0 := le_antisymm (le_of_not_gt hn) bot_le
      have hnot : ∀ᵐ ω ∂μ, ¬LineFrequentLow Fr (-(a:ℝ)) ω := by
        rw [ae_iff]; simpa only [not_not] using hz
      exact hnot.mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ h => (ha h).elim
  refine ⟨h,abs_le.mpr ⟨hhlo,hhhi⟩,?_⟩
  filter_upwards [ae_all_iff.mpr hlow,ae_all_iff.mpr hhigh] with ω hlo hhi A hA ε he
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (show h-ε<h by linarith only [he])
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (show h<h+ε by linarith only [he])
  obtain ⟨C,hC⟩ := exists_nat_gt A
  obtain ⟨N,hN⟩ := no_frequent_low F b ω (hlo b hb') C
  obtain ⟨N',hN'⟩ := no_frequent_low Fr (-c) ω (hhi c hc) C
  let δ := min (1/((N:ℝ)+1)) (1/((N':ℝ)+1))
  refine ⟨δ,by dsimp [δ]; positivity,fun θ hθ hθ' x hx => ?_⟩
  have hθ0 : 0<(θ:ℝ) := by exact_mod_cast hθ
  have hx' := hx.trans (div_le_div_of_nonneg_right hC.le hθ0.le)
  have h₁ := hN θ hθ (hθ'.trans_le (min_le_left _ _)) x hx'
  have h₂ := hN' θ hθ (hθ'.trans_le (min_le_right _ _)) x hx'
  dsimp [Fr] at h₂
  exact abs_le.mpr ⟨by linarith only [h₁,hb],by linarith only [h₂,hc']⟩

end
end FiniteRange.Games
