import FiniteRange.Games.Assembly.TailEvent
import FiniteRange.Games.Assembly.LineSlopeCommon
import FiniteRange.Games.Assembly.LineExteriorRate
import FiniteRange.Games.Assembly.StrongBall
import FiniteRange.Games.Assembly.DiscountRate
import FiniteRange.Games.Assembly.LineRootLaw

/-! L8. Stationarity and a polynomial union transfer each fixed-slope
point tail to a proportional interval. A finite net in the dense tested
set transfers it to all compact coefficients. The block comparison
then gives the corresponding reciprocal-discount box estimate. -/
open Filter MeasureTheory Set FiniteRange.Shared
namespace FiniteRange.Games
noncomputable section
variable {I J Ω : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem lineTilt_as_lattice (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (p : ℝ) :
    lineTilt q g p=latticeGame q (fun x i j => g x i j-p*(q i j:ℝ)) := by
  have he : (lineTilt q g p).reward=fun x i j => g x i j-p*(q i j:ℝ) := by
    funext x i j
    exact lineTilt_reward q g p x i j
  exact congrArg (fun f => Game.mk f (fun x i j => x+q i j)) he

theorem lineTilt_shift_average (q : I→J→ℤ) (g : ℤ→I→J→ℝ) (rule : Rule)
    (p : ℝ) (n : ℕ) (x y : ℤ) :
    (lineTilt q (fun z => g (z+y)) p).average rule n x=
      (lineTilt q g p).average rule n (x+y) := by
  rw [lineTilt_as_lattice,lineTilt_as_lattice,Game.average,Game.average,Game.total,Game.total]
  rw [lattice_shift_evaluation q (fun z i j => g z i j-p*(q i j:ℝ)) y rule 1 1 n x]

omit [IsProbabilityMeasure μ] in
theorem lineTilt_average_stationary (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (rule : Rule) (p h ε : ℝ) (n : ℕ) (x : ℤ) :
    μ.real {ω | ε< |(lineTilt q (g ω) p).average rule n x-h|}=
      μ.real {ω | ε< |(lineTilt q (g ω) p).average rule n 0-h|} := by
  let E : Set (PayoffField ℤ I J) := {f | ε< |(lineTilt q f p).average rule n 0-h|}
  have hm : MeasurableSet E := measurableSet_lt measurable_const
    (((continuous_line_average q rule 0 p n).sub continuous_const).abs.measurable)
  have he : {ω | ε< |(lineTilt q (g ω) p).average rule n x-h|}=
      (fun ω z => g ω (z+x)) ⁻¹' E := by
    ext ω
    change _ ↔ ε< |(lineTilt q (fun z => g ω (z+x)) p).average rule n 0-h|
    rw [lineTilt_shift_average,zero_add]; rfl
  have hg' : Measurable (fun ω z => g ω (z+x)) :=
    measurable_pi_iff.mpr (fun z => (measurable_pi_apply (z+x)).comp hg)
  rw [he,measureReal_def,← Measure.map_apply hg' hm,hs x,Measure.map_apply hg hm]
  rfl

theorem lineTilt_point_power_box (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (rule : Rule) (p h : ℝ) (i : ℕ)
    {A ε : ℝ} (hA : 0≤A)
    (ht : (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | ε< |(lineTilt q (g ω) p).average rule n 0-h|})) :
    (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | ∃ x : ℤ, |(x:ℝ)|≤A*n ∧ ε< |(lineTilt q (g ω) p).average rule n x-h|}) := by
  let f := fun n : ℕ => μ.real {ω | ε< |(lineTilt q (g ω) p).average rule n 0-h|}
  have hpow := strong_polynomial ht (fun _ => measureReal_nonneg) (show 0<2*A+1 by positivity) 1
  apply (TailKind.strong i).horizons.mono _ hpow
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S := lineRadiusBall (A*(n:ℝ))
  let E := fun x : ℤ => {ω | ε< |(lineTilt q (g ω) p).average rule n x-h|}
  have hc : (S.card:ℝ)≤(2*A+1)*(n:ℝ) := by
    have hR : 0≤A*(n:ℝ) := by positivity
    have hfloor : 0≤⌊A*(n:ℝ)⌋ := Int.floor_nonneg.mpr hR
    have he : (S.card:ℤ)=2*⌊A*(n:ℝ)⌋+1 := by dsimp [S,lineRadiusBall]; rw [Int.card_Icc,Int.toNat_of_nonneg (by omega)]; ring
    have he' : (S.card:ℝ)=2*(⌊A*(n:ℝ)⌋:ℝ)+1 := by exact_mod_cast he
    rw [he']
    have hn' : (1:ℝ)≤n := by exact_mod_cast hn
    linarith only [Int.floor_le (A*(n:ℝ)),hn']
  have hsub : {ω | ∃ x : ℤ, |(x:ℝ)|≤A*n ∧ ε< |(lineTilt q (g ω) p).average rule n x-h|}
      ⊆ ⋃ x∈S,E x := by
    rintro ω ⟨x,hx,he⟩
    apply mem_biUnion ((lineRadiusBall_mem _ _).mpr _ ) he
    rwa [line_distance,zero_sub,Int.cast_neg,abs_neg]
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le S E).trans ?_)
  have he (x : ℤ) : μ.real (E x)=f n := lineTilt_average_stationary q g hg hs rule p h ε n x
  simp only [he,Finset.sum_const,nsmul_eq_mul,pow_one]
  exact mul_le_mul_of_nonneg_right hc measureReal_nonneg

theorem line_common_slope_power (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (hg : Measurable g) (hs : Stationary μ g) (rule : Rule)
    {D : ℕ} (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    (s : Set ℝ) (hdense : Dense s) (h : ℝ→ℝ) (hh : LipschitzWith (D:NNReal) h)
    (i : ℕ) (ht : ∀ p∈s, ∀ ε>0, (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real {ω | ε< |(lineTilt q (g ω) p).average rule n 0-h p|})) :
    LineBoxPower μ q g rule h i := by
  intro A B ε hA hB he
  let R := (TailKind.strong i).horizons
  let δ := ε/(4*((D:ℝ)+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hcover : Icc (-B) B⊆⋃ p : s,Metric.ball (p:ℝ) δ := by
    intro p _
    obtain ⟨r,hr,hrp⟩ := Metric.mem_closure_iff.mp (hdense p) δ hδ
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,by simpa [Metric.mem_ball,dist_comm] using hrp⟩
  obtain ⟨N,hN⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : s => Metric.ball (p:ℝ) δ) (fun _ => Metric.isOpen_ball) hcover
  have hpoint (r : s) : ∀ᶠ z in R.good μ, ∀ x : ℤ, |(x:ℝ)|≤A*z.1 →
      |(lineTilt q (g z.2) r.val).average rule z.1 x-h r.val|≤ε/2 := by
    rw [R.eventually_pair μ]
    apply R.mono _ (lineTilt_point_power_box q g hg hs rule r.val (h r.val) i hA.le
      (ht r.val r.property _ (half_pos he)))
    exact Eventually.of_forall fun n => measureReal_mono (by
      intro ω hw
      push Not at hw
      exact hw)
  have hnet : ∀ᶠ z in R.good μ, ∀ r∈N, ∀ x : ℤ, |(x:ℝ)|≤A*z.1 →
      |(lineTilt q (g z.2) r.val).average rule z.1 x-h r.val|≤ε/2 :=
    (eventually_all_finset N).mpr (fun r _ => hpoint r)
  have hgood : ∀ᶠ z in R.good μ, LineBoxGood q (g z.2) rule h A B ε z.1 := by
    filter_upwards [hnet,rate_pos R μ] with z hz hn x p hx hp
    obtain ⟨r,hr⟩ := mem_iUnion.mp (hN (abs_le.mp hp))
    obtain ⟨hrN,hpr⟩ := mem_iUnion.mp hr
    have hd : (D:ℝ)*dist p r.val≤ε/4 := by
      apply (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hpr).le (Nat.cast_nonneg D)).trans
      dsimp [δ]
      exact (mul_le_mul_of_nonneg_right (show (D:ℝ)≤(D:ℝ)+1 by linarith)
        (by positivity)).trans_eq (by field_simp)
    have h₁ := lineTilt_average_lipschitz q (g z.2) rule hmove p r.val hn x
    have h₂ := hz r hrN x hx
    have h₃ := hh.dist_le_mul r.val p
    rw [Real.dist_eq,dist_comm r.val p] at h₃
    let a := (lineTilt q (g z.2) p).average rule z.1 x
    let b := (lineTilt q (g z.2) r.val).average rule z.1 x
    change |a-h p|≤ε
    rw [show a-h p=(a-b)+((b-h r.val)+(h r.val-h p)) by ring]
    exact (abs_add_le _ _).trans (by
      have htri := abs_add_le (b-h r.val) (h r.val-h p)
      dsimp [a,b] at *
      push_cast at h₃
      linarith only [h₁,h₂,h₃,hd,htri])
  exact (R.eventually_pair μ).mp hgood

def LineDiscountBoxPower (μ : Measure Ω) (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (rule : Rule) (h : ℝ→ℝ) (i : ℕ) : Prop :=
  ∀ A B ε : ℝ, 0<A → 0<B → 0<ε → (TailKind.strong i).small atTop id
    (fun t : ℝ => μ.real {ω | ∃ (x : ℤ) (p : ℝ), |(x:ℝ)|≤A*t ∧ |p|≤B ∧
      ε< |(lineTilt q (g ω) p).discountValue rule (1/t) x-h p|})

theorem LineBoxPower.discount {q : I→J→ℤ} {g : Ω→PayoffField ℤ I J} {rule : Rule}
    {D : ℕ} (hmove : ∀ i j, |(q i j:ℝ)|≤D)
    {M : ℝ} (hM : 0≤M) (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    {h : ℝ→ℝ} (hh : LipschitzWith (D:NNReal) h) {i : ℕ}
    (hp : LineBoxPower μ q g rule h i) : LineDiscountBoxPower μ q g rule h i := by
  intro A B ε hA hB he
  let P := {p : ℝ | |p|≤B}
  let G := fun ω (p : P) => lineTilt q (g ω) p.val
  let v := fun p : P => h p.val
  let M' := max M |h 0|+(D:ℝ)*B
  have hM' : 0≤M' := by dsimp [M']; positivity
  have hv (p : P) : |v p|≤M' := by
    have hi := hh.dist_le_mul p.val 0
    rw [Real.dist_eq,Real.dist_eq,sub_zero] at hi
    have htri := abs_add_le (h p.val-h 0) (h 0)
    rw [sub_add_cancel] at htri
    dsimp [v,M']
    push_cast at hi
    linarith only [hi,htri,le_max_right M |h 0|,mul_le_mul_of_nonneg_left p.property (Nat.cast_nonneg (α:=ℝ) D)]
  have hpay' : ∀ᵐ ω ∂μ, ∀ (p : P) x i j, |(G ω p).reward x i j|≤M' := by
    filter_upwards [hpay] with ω hw p x i j
    apply (lineTilt_bound q (g ω) hw hmove p.val x i j).trans
    dsimp [M']
    linarith only [le_max_left M |h 0|,mul_le_mul_of_nonneg_left p.property (Nat.cast_nonneg (α:=ℝ) D)]
  have hstep : ∀ᵐ ω ∂μ, ∀ (p : P) x i j, dist ((G ω p).next x i j) x≤(D:ℝ) :=
    Eventually.of_forall fun ω p x i j => line_move_distance q hmove x i j
  have hhor : ∀ A'≥0, ∀ e>0, (TailKind.strong i).small atTop Nat.cast
      (fun n => μ.real (horizonBad G rule 0 v A' e n)) := by
    intro A' hA' e he'
    apply (TailKind.strong i).horizons.mono _ (hp (A'+1) B e (by linarith) hB he')
    exact Eventually.of_forall fun n => measureReal_mono (by
      rintro ω ⟨p,x,hx,hbad⟩ hw
      apply not_le.mpr hbad
      apply hw x p.val _ p.property
      rw [line_distance,zero_sub,Int.cast_neg,abs_neg] at hx
      exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
  have ht := discount_tail_of_horizon G rule 0 v hM' (Nat.cast_nonneg D) hv hpay' hstep
    (.strong i) hhor A hA.le ε he
  apply ((TailKind.strong i).rate tendsto_id).mono _ ht
  exact Eventually.of_forall fun t => measureReal_mono (by
    rintro ω ⟨x,p,hx,hp,hbad⟩
    exact ⟨⟨p,hp⟩,x,by rwa [line_distance,zero_sub,Int.cast_neg,abs_neg],hbad⟩)

end
end FiniteRange.Games
