import FiniteRange.Games.Assembly.LineCostContinuity
import FiniteRange.Games.Assembly.RootRecurrence
import FiniteRange.Games.Assembly.LineExtremeEvents
import FiniteRange.Games.Assembly.LineMarkedApplication

/-! L1–L4. The actual stationary line-game gap is incompatible with
recurrent weighted low roots on the positive progression and reflected
high roots on the negative progression. Those are precisely the two
profiles in the checked deterministic contradiction. -/
open Filter Topology Set MeasureTheory
namespace FiniteRange.Games
noncomputable section
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [IsProbabilityMeasure μ] in
theorem line_unit_ergodic (T U : Ω≃ᵐΩ) (hT : MeasurePreserving T μ μ)
    (hU : Ergodic U μ) (shift : ℤ→Ω→Ω) {m : ℤ} (hm : 0<m)
    (hpos : ∀ n : ℕ, shift (n:ℤ)=T^[n])
    (hUpos : ∀ n : ℕ, U^[n]=shift ((n:ℤ)*m)) : Ergodic T μ := by
  have he : (U:Ω→Ω)=T^[m.toNat] := by
    have hh := hUpos 1
    simp only [Function.iterate_one,Nat.cast_one,one_mul] at hh
    rw [hh,← Int.toNat_of_nonneg hm.le,hpos,Int.toNat_natCast]
  refine ⟨hT,⟨fun S hS hInv => ?_⟩⟩
  have hrec : ∀ n : ℕ, (T^[n])⁻¹' S=S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ',preimage_comp,hInv,ih]
  exact hU.toPreErgodic.aeconst_set hS (by rw [he,hrec])

theorem stationary_line_no_gap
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
    (hcost : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, (latticeGame q (g ω)).resolvent rule θ x-
        (latticeGame q (g ω)).resolvent rule θ (x+m)≤K ω x)
    (hlow : ∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω => (latticeGame q (g ω)).resolvent rule θ)
      (a-5*η) ω)
    (hhigh : ∀ᵐ ω ∂μ, LineFrequentLow (fun θ ω x => -(latticeGame q (g ω)).resolvent rule θ x)
      (-a-5*η) ω) : False := by
  let F := fun (θ : ℚ) ω => (latticeGame q (g ω)).resolvent rule θ
  let Fr := fun (θ : ℚ) ω x => -F θ ω (-x)
  let Kr := fun ω x => K ω (-x-m)
  let Sr := fun k : ℤ => shift (-k)
  let ε := η/(8*(D:ℝ))
  have hD0 : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have hε : 0<ε := by dsimp [ε]; positivity
  have hgain : 4*ε*(D:ℝ)<4*η := by
    have he : 4*ε*(D:ℝ)=η/2 := by dsimp [ε]; field_simp; norm_num
    linarith only [he,hη]
  obtain ⟨hmes,hstatF,hbound⟩ := line_resolvent_family q g rule shift hM hg hpay hstatG
  have hgapL : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ),
      0<θ ∧ (θ:ℝ)<t ∧ |(r:ℝ)|≤C/(θ:ℝ) ∧ (θ:ℝ)*F θ ω r<a-5*η :=
    hlow.mono fun ω hw => lineFrequentLow_gap F _ ω hw
  have hgapH : ∀ᵐ ω ∂μ, ∃ C≥0, ∀ t>0, ∃ (θ : ℚ) (r : ℤ),
      0<θ ∧ (θ:ℝ)<t ∧ |(r:ℝ)|≤C/(θ:ℝ) ∧ (θ:ℝ)*Fr θ ω r< -a-5*η := by
    filter_upwards [hhigh] with ω hw
    obtain ⟨C,hC,hgap⟩ := lineFrequentLow_gap _ _ ω hw
    refine ⟨C,hC,fun t ht => ?_⟩
    obtain ⟨θ,r,hθ,hθ',hr,hval⟩ := hgap t ht
    exact ⟨θ,-r,hθ,hθ',by simpa only [Int.cast_neg,abs_neg] using hr,by simpa only [Fr,neg_neg] using hval⟩
  have hmesR : ∀ θ : ℚ, 0<θ → ∀ x, AEMeasurable (fun ω => Fr θ ω x) μ :=
    fun θ hθ x => (hmes θ hθ (-x)).neg
  have hstatFR : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ k x, Fr θ (Sr k ω) x=Fr θ ω (x+k) := by
    filter_upwards [hstatF] with ω hw θ hθ k x
    dsimp [Fr,Sr,F]
    rw [hw θ hθ (-k) (-x),show -x + -k=-(x+k) by ring]
  have hstatKR : ∀ᵐ ω ∂μ, ∀ k x, Kr (Sr k ω) x=Kr ω (x+k) := by
    filter_upwards [hstatK] with ω hw k x
    dsimp [Kr,Sr]
    rw [hw (-k) (-x-m),show -x-m + -k=-(x+k)-m by ring]
  have hKiR : Integrable (fun ω => Kr ω (-m)) μ := by
    simpa only [Kr,neg_neg,sub_self] using hKi 0
  have hKR : ∀ᵐ ω ∂μ, ∀ x, 0≤Kr ω x := hK.mono fun _ hw x => hw (-x-m)
  have hboundR : ∀ᵐ ω ∂μ, ∀ θ : ℚ, 0<θ → ∀ x, |(θ:ℝ)*Fr θ ω x|≤M := by
    filter_upwards [hbound] with ω hw θ hθ x
    simpa only [Fr,mul_neg,abs_neg] using hw θ hθ (-x)
  have hcostR : ∀ᵐ ω ∂μ, ∃ δ>0, ∀ θ : ℚ, 0<θ → (θ:ℝ)<δ →
      ∀ x, Fr θ ω x-Fr θ ω (x+m)≤Kr ω x := by
    filter_upwards [hcost] with ω hw
    obtain ⟨δ,hδ,hw⟩ := hw
    refine ⟨δ,hδ,fun θ hθ hθ' x => ?_⟩
    have hh := reflected_line_cost (F θ ω) (K ω) m (fun x => by linarith only [hw θ hθ hθ' x]) x
    dsimp [Fr,Kr]
    linarith only [hh]
  have hrootL := positive_rational_low_roots T hT shift hpos hneg hX6 F K hη hε hM hm
    hmes hstatF hstatK (hKi (-m)) hK hbound hcost hgapL
  have hposR : ∀ n : ℕ, Sr (n:ℤ)=T.symm^[n] := hneg
  have hnegR : ∀ n : ℕ, Sr (-(n:ℤ))=T.symm.symm^[n] := by
    intro n
    simpa only [Sr,neg_neg,MeasurableEquiv.symm_symm] using hpos n
  have hrootH := positive_rational_low_roots T.symm (hT.symm T) Sr hposR hnegR hX6
    Fr Kr (a:= -a) hη hε hM hm hmesR hstatFR hstatKR hKiR hKR hboundR hcostR hgapH
  have hrecL := rational_mark_recurrence U hU hX6 shift m hUpos F hmes hstatF hrootL
  have hrecH := rational_mark_recurrence U.symm hU.symm hX6 Sr m hUneg Fr hmesR hstatFR hrootH
  obtain ⟨ω,hrecL,hrecH,hpay,hK,hcost⟩ :=
    (hrecL.and (hrecH.and (hpay.and (hK.and hcost)))).exists
  obtain ⟨kL,hKL⟩ := hrecL
  obtain ⟨kH,hKH⟩ := hrecH
  obtain ⟨δ₀,hδ₀,hcost⟩ := hcost
  let G := latticeGame q (g ω)
  have hcostReal : ∀ r, 0<r → r≤δ₀/2 → ∀ x, G.resolvent rule r x≤
      G.resolvent rule r (x+m)+K ω x := by
    intro r hr hr' x
    have hlt : r<δ₀ := by linarith only [hr',hδ₀]
    have hh := G.resolvent_rational_cost rule hM hpay x (x+m) (K ω x) δ₀
      (fun θ hθ hθ' => hcost θ hθ hθ' x) hr hlt
    linarith only [hh]
  obtain ⟨θ,hθ,hθ0,hL⟩ := rational_root_sequence F a η ε ω ((kL:ℤ)*m) hKL (half_pos hδ₀)
  obtain ⟨δ,hδ,hδ0,hH⟩ := rational_root_sequence Fr (-a) η ε ω ((kH:ℤ)*m) hKH (half_pos hδ₀)
  apply lattice_discount_marked_contradiction q (g ω) rule hM hpay hmove hη hε hgain hm
    (K ω) hK (fun i => (δ i:ℝ)) (fun j => (θ j:ℝ))
    (fun i => by exact_mod_cast (hδ i).1) (fun j => by exact_mod_cast (hθ j).1)
    (fun i => (hδ i).2.le) (fun j => (hθ j).2.le) hδ0 hθ0 hcostReal kL kH
    (fun j => (hL j).1.le)
  · intro j z hz
    have hh := (hL j).2 z hz
    push_cast at hh
    exact hh
  · intro i
    have hh := (hH i).1
    change (δ i:ℝ)*(-G.resolvent rule (δ i) (-((kH:ℤ)*m)))< -a-4*η at hh
    linarith only [hh]
  · intro i z hz
    have hh := (hH i).2 (-z) (by omega)
    change -ε*(((kH:ℤ)*m-(-z):ℤ):ℝ)≤
      -G.resolvent rule (δ i) (-(-z))-(-G.resolvent rule (δ i) (-((kH:ℤ)*m))) at hh
    push_cast at hh
    rw [neg_neg z] at hh
    linarith only [hh]

end
end FiniteRange.Games
