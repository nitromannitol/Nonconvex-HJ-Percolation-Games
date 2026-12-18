import FiniteRange.Games.BlockSeparation
import FiniteRange.Games.ColoredRegions
import FiniteRange.Games.CanonicalField

/-! O2: fixed-length repeated nonzero displacement blocks have a
uniform exponentially concentrated sum of normalized block rewards.
Stationarity supplies the same mean at every block location. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

def endpointBlock (q : A → Site d) (m : ℕ) (z : Site d) (g : Site d → A → ℝ) (x : Site d) : ℝ :=
  endpointTotal q (shiftField x g) m 0 z/m

omit [Nonempty A] in
theorem endpointBlock_measurable (q : A → Site d) (m : ℕ) (z : Site d)
    (g : Ω → Site d → A → ℝ) (hg : Measurable g) (x : Site d) :
    Measurable (fun ω => endpointBlock q m z (g ω) x) :=
  (endpointTotal_measurable q _ ((shiftFieldEquiv x).measurable.comp hg) m 0 z).div_const _

omit [Nonempty A] in
theorem endpointBlock_range (q : A → Site d) (m : ℕ) (z : Site d)
    (hfeas : ∃ w : List A, w.length=m ∧ pathDisplacement q w=z)
    (g : Site d → A → ℝ) {B : ℝ} (hB : 0≤B) (hg : ∀ y i, 0≤g y i∧g y i≤B) (x : Site d) :
    0≤endpointBlock q m z g x ∧ endpointBlock q m z g x≤B := by
  obtain ⟨w,hw,_,he⟩ := endpointTotal_attained q (shiftField x g)
    (fun y i => (hg (y+x) i).1) m 0 z (by
      obtain ⟨w,hw,hz⟩ := hfeas
      exact ⟨w,hw,by simpa using hz⟩)
  have h := pathReward_bound q (shiftField x g) (fun y i => hg (y+x) i) 0 w
  unfold endpointBlock
  rw [← he,← hw]
  by_cases hw₀ : w.length=0
  · simp [hw₀,hB]
  · have hw' : (0:ℝ)<w.length := by exact_mod_cast Nat.pos_of_ne_zero hw₀
    exact ⟨div_nonneg h.1 hw'.le,(div_le_iff₀ hw').mpr h.2⟩

theorem endpointBlock_mean_eq (q : A → Site d) (m : ℕ) (z : Site d)
    (g : Ω → Site d → A → ℝ) (hg : Measurable g)
    (hs : Stationary μ (fun ω y i (_ : Unit) => g ω y i)) (x : Site d) :
    (∫ ω, endpointBlock q m z (g ω) x ∂μ)=∫ ω, endpointBlock q m z (g ω) 0 ∂μ := by
  have hp := canonical_scalar_shift_preserving g hg hs x
  let f := fun g : Site d → A → ℝ => endpointBlock q m z g 0
  have hf : Measurable f := endpointBlock_measurable q m z id measurable_id 0
  have h := hp.integral_comp' (f := shiftFieldEquiv x) f
  have he : ∀ g : Site d → A → ℝ, f (shiftField x g)=endpointBlock q m z g x := by
    intro g
    have hshift : shiftField (0:Site d) (shiftField x g)=shiftField x g := by funext y i; simp [shiftField]
    simp only [f,endpointBlock,hshift]
  change (∫ f', f (shiftField x f') ∂μ.map g)=(∫ f', f f' ∂μ.map g) at h
  simp_rw [he] at h
  have hfX : Measurable (fun f : Site d → A → ℝ => endpointBlock q m z f x) := endpointBlock_measurable q m z id measurable_id x
  rw [integral_map hg.aemeasurable hfX.aemeasurable.aestronglyMeasurable,
    integral_map hg.aemeasurable hf.aemeasurable.aestronglyMeasurable] at h
  exact h

theorem endpointBlock_sum_tail (q : A → Site d) (m : ℕ) (z : Site d) (hz : z≠0)
    (hfeas : ∃ w : List A, w.length=m ∧ pathDisplacement q w=z)
    (g : Ω → Site d → A → ℝ) (hg : Measurable g)
    (hs : Stationary μ (fun ω y i (_ : Unit) => g ω y i))
    (hd : FiniteRangeDependence (fun y z => dist (embed y) (embed z)) μ
      (fun ω y i (_ : Unit) => g ω y i))
    {B : ℝ} (hB : 0<B) (hpay : ∀ᵐ ω ∂μ, ∀ y i, 0≤g ω y i∧g ω y i≤B)
    {η : ℝ} (hη : 0<η) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ x : Site d, ∀ j : ℕ,
      μ.real {ω | η*j< |∑ k∈Finset.range j,
        (endpointBlock q m z (g ω) (x+k • z)-∫ ω', endpointBlock q m z (g ω') 0 ∂μ)|}≤
        C*Real.exp (-c*j) := by
  classical
  obtain ⟨ρ,hρ,hdep⟩ := hd
  obtain ⟨K,hK,hsep⟩ := repeated_block_separation z hz (endpointSupport q m) (ρ+1)
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  let c := η^2/(2*(K:ℝ)^2*B^2)
  refine ⟨c,2*K,by dsimp [c]; positivity,by positivity,?_⟩
  intro x j
  let F := fun (k : ℕ) ω => endpointBlock q m z (g ω) (x+k • z)
  let regions := fun k : ℕ => (fun y => y+(x+k • z)) '' (endpointSupport q m : Set (Site d))
  let color := fun k : ℕ => (⟨k%K,Nat.mod_lt _ hK⟩:Fin K)
  have hSep (i : ℕ) (_hi : i∈Finset.range j) (k : ℕ) (_hk : k∈Finset.range j)
      (hik : i≠k) (he : color i=color k) :
      ∀ a∈regions i, ∀ b∈regions k, ρ+1≤dist (embed a) (embed b) :=
    hsep x i k hik (congrArg Fin.val he)
  let t := η/(K*B^2)
  have ht : 0≤t := by dsimp [t]; positivity
  have hF (i : ℕ) : Measurable[restrictionSigma (fun ω y i (_ : Unit) => g ω y i) (regions i)] (F i) :=
    (endpoint_shift_measurable_restriction q m z (x+i • z) g).div_const _
  have hb (i : ℕ) : ∀ᵐ ω ∂μ, F i ω∈Set.Icc (-B) B := by
    filter_upwards [hpay] with ω hω
    have hr := endpointBlock_range q m z hfeas (g ω) hB.le hω (x+i • z)
    exact ⟨(neg_nonpos.mpr hB.le).trans hr.1,hr.2⟩
  have h := colored_region_sum_tail (fun ω y i (_ : Unit) => g ω y i)
    (fun y z => dist (embed y) (embed z)) (show ρ<ρ+1 by linarith) hdep
    (Finset.range j) hK color regions hSep F hF (fun i => endpointBlock_measurable q m z g hg _) B hb
    (s := η*j) ht
  have hmean (i : ℕ) : (∫ ω, F i ω ∂μ)=∫ ω, endpointBlock q m z (g ω) 0 ∂μ :=
    endpointBlock_mean_eq q m z g hg hs _
  simp_rw [hmean] at h
  apply h.trans_eq
  congr 1
  congr 1
  have hnorm : ‖B-(-B)‖₊/2=(⟨B,hB.le⟩:ℝ≥0) := by
    apply NNReal.eq
    simp only [NNReal.coe_div,coe_nnnorm,Real.norm_eq_abs,NNReal.coe_ofNat]
    rw [abs_of_nonneg (by linarith)]
    change (B- -B)/2=B
    ring
  rw [hnorm,Finset.card_range]
  push_cast
  change -t*(η*j/K)+(j:ℝ)*B^2*t^2/2= -c*j
  dsimp [t,c]
  field_simp
  ring

end
end FiniteRange.Games
