import FiniteRange.Games.PathLimit
import FiniteRange.Games.RandomField
import Mathlib.Dynamics.Ergodic.Ergodic

/-! O2: the fixed-endpoint subadditive argument. X14 is precisely the
almost-sure, invariant-limit and mean conclusion of Kingman's theorem
for integrable subadditive sequences under a preserving shift. -/

open Filter Topology MeasureTheory

namespace FiniteRange.Games

noncomputable section

/-- X14, nonergodic form, on a probability-preserving transformation.
Only the almost-sure limit is used in the fixed-endpoint passage here. -/
def X14Subadditive {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ (T : Ω → Ω), MeasurePreserving T μ μ → ∀ f : ℕ → Ω → ℝ,
    (∀ n, Integrable (f n) μ) →
    (∀ᵐ ω ∂μ, ∀ n m, f (n+m) ω ≤ f n ω+f m (T^[n] ω)) →
    (∃ B : ℝ, ∀ n, -B*n ≤ ∫ ω, f n ω ∂μ) →
    ∃ v : Ω → ℝ, Integrable v μ ∧ (∀ᵐ ω ∂μ, v (T ω)=v ω) ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => f n ω/(n:ℝ)) atTop (𝓝 (v ω))) ∧
      (∫ ω, v ω ∂μ) = sInf {a : ℝ | ∃ n : ℕ, 0<n ∧ a=(∫ ω, f n ω ∂μ)/n}

variable {X A Ω : Type*} [AddCommGroup X] [DecidableEq X]
variable [Fintype A] [DecidableEq A] [MeasurableSpace Ω]

omit [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem pathReward_measurable (q : A → X) (g : Ω → X → A → ℝ) (hg : Measurable g)
    (x : X) (w : List A) : Measurable (fun ω => pathReward q (g ω) x w) := by
  induction w generalizing x with
  | nil => exact measurable_const
  | cons i w ih =>
    exact ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hg)).add (ih _)

omit [DecidableEq A] in
theorem endpointTotal_measurable (q : A → X) (g : Ω → X → A → ℝ) (hg : Measurable g)
    (n : ℕ) (x z : X) : Measurable (fun ω => endpointTotal q (g ω) n x z) := by
  classical
  let S := (actionWords (A := A) n).filter (fun w => x+pathDisplacement q w=z)
  let F (a : Option ↥S) (ω : Ω) : ℝ :=
    match a with
    | none => 0
    | some w => pathReward q (g ω) x w
  have hF : ∀ a, Measurable (F a) := by
    intro a
    cases a with
    | none => exact measurable_const
    | some w => exact pathReward_measurable q g hg x w
  have he : (fun ω => endpointTotal q (g ω) n x z) =
      (fun ω => finiteMax (fun a => F a ω)) := by
    funext ω
    apply le_antisymm
    · have hm := Finset.max'_mem (endpointValues q (g ω) n x z) (by simp [endpointValues])
      change endpointTotal q (g ω) n x z ∈ endpointValues q (g ω) n x z at hm
      simp only [endpointValues,Finset.mem_insert,Finset.mem_image,Finset.mem_filter] at hm
      rcases hm with hz|⟨w,⟨hw,hz⟩,he⟩
      · rw [hz]
        exact le_finiteMax (fun a => F a ω) none
      · rw [← he]
        exact le_finiteMax (fun a => F a ω) (some ⟨w,Finset.mem_filter.mpr ⟨hw,hz⟩⟩)
    · apply finiteMax_le
      intro a
      cases a with
      | none => exact endpointTotal_nonneg q (g ω) n x z
      | some w =>
        obtain ⟨hw,hz⟩ := Finset.mem_filter.mp w.property
        exact pathReward_le_endpointTotal q (g ω) n x z w (mem_actionWords.mp hw) hz
  rw [he]
  exact measurable_finiteMax hF

omit [Fintype A] [DecidableEq A] [MeasurableSpace Ω] [DecidableEq X] in
theorem pathReward_translate (q : A → X) (g : X → A → ℝ) (z x : X) (w : List A) :
    pathReward q (fun x => g (x+z)) x w = pathReward q g (x+z) w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    simp only [pathReward,ih]
    rw [show x+q i+z=x+z+q i by abel]

omit [DecidableEq A] in
/-- Fixed endpoint totals are covariant under every translation, whenever
the segment is feasible. -/
theorem endpointTotal_translate (q : A → X) (g : X → A → ℝ) (hg : ∀ x i, 0≤g x i)
    (n : ℕ) (z x y : X) (hreach : ∃ w : List A, w.length=n ∧ x+pathDisplacement q w=y) :
    endpointTotal q (fun x => g (x+z)) n x y =
      endpointTotal q g n (x+z) (y+z) := by
  obtain ⟨w,hw,hy,hval⟩ := endpointTotal_attained q (fun x => g (x+z))
    (fun x i => hg (x+z) i) n x y hreach
  have hreach' : ∃ w : List A, w.length=n ∧ x+z+pathDisplacement q w=y+z :=
    ⟨w,hw,by rw [show x+z+pathDisplacement q w=x+pathDisplacement q w+z by abel,hy]⟩
  obtain ⟨v,hv,hy',hval'⟩ := endpointTotal_attained q g hg n (x+z) (y+z) hreach'
  apply le_antisymm
  · rw [← hval,pathReward_translate]
    exact pathReward_le_endpointTotal q g n (x+z) (y+z) w hw (by
      rw [show x+z+pathDisplacement q w=x+pathDisplacement q w+z by abel,hy])
  · rw [← hval',← pathReward_translate q g z x]
    apply pathReward_le_endpointTotal q (fun x => g (x+z)) n x y v hv
    exact add_right_cancel (by simpa only [add_assoc,add_comm z] using hy')

def shiftField (z : X) (f : X → A → ℝ) : X → A → ℝ := fun x => f (x+z)

omit [DecidableEq X] [Fintype A] [DecidableEq A] in
theorem shiftField_iterate (z : X) (n : ℕ) (f : X → A → ℝ) :
    (shiftField z)^[n] f = shiftField (n • z) f := by
  induction n with
  | zero => funext x; simp [shiftField]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x i
    simp only [shiftField,succ_nsmul]
    rw [show x+z+n • z=x+(n • z+z) by abel]

/-- At any feasible nonzero displacement template, the expected segment
limit follows from X14 applied to the negative fixed-endpoint maxima.
The hypotheses are stated on the canonical field's translation law. -/
theorem segment_limit_data_ae (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (s : Multiset A) (hs : templateDisplacement q s≠0)
    {B : ℝ} (_hB : 0≤B) (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i ∧ g x i≤B)
    (hstat : MeasurePreserving (shiftField (templateDisplacement q s)) μ μ)
    (hX14 : X14Subadditive μ) :
    ∃ v : (X → A → ℝ) → ℝ, Integrable v μ ∧
      (∀ᵐ g ∂μ, v (shiftField (templateDisplacement q s) g)=v g) ∧
      (∀ᵐ g ∂μ, Tendsto (segmentAverage q g 0 s) atTop (𝓝 (-v g/s.card))) ∧
      (∫ g, v g ∂μ)=sInf {a : ℝ | ∃ n : ℕ, 0<n ∧
        a=(∫ g, -endpointTotal q g (n*s.card) 0 (n • templateDisplacement q s) ∂μ)/n} := by
  let d := templateDisplacement q s
  let l := s.card
  have hl : 0<l := by
    by_contra! h
    have hz : s=0 := Multiset.card_eq_zero.mp (by dsimp [l] at h; omega)
    exact hs (by simp [hz,templateDisplacement])
  let F : ℕ → (X → A → ℝ) → ℝ := fun n g => -endpointTotal q g (n*l) 0 (n • d)
  have hF (n : ℕ) : Measurable (F n) :=
    (endpointTotal_measurable q id measurable_id (n*l) 0 (n • d)).neg
  have hbound : ∀ᵐ g ∂μ, ∀ n, F n g ∈ Set.Icc (-(B*(n*l:ℕ))) 0 := by
    filter_upwards [hpay] with g hg
    intro n
    obtain ⟨w,hw,_,he⟩ := segmentTotal_attained q g (fun x i => (hg x i).1) (0:X) s n
    have hb := pathReward_bound q g hg 0 w
    rw [hw,he,zero_add] at hb
    exact ⟨neg_le_neg hb.2,neg_nonpos.mpr hb.1⟩
  have hi (n : ℕ) : Integrable (F n) μ :=
    Integrable.of_mem_Icc _ _ (hF n).aemeasurable (hbound.mono fun _ h => h n)
  have hsub : ∀ᵐ g ∂μ, ∀ n m, F (n+m) g ≤ F n g+F m ((shiftField d)^[n] g) := by
    filter_upwards [hpay] with g hg
    intro n m
    have hfeas (j : ℕ) : ∃ w : List A, w.length=j*l ∧ pathDisplacement q w=j • d := by
      let w := (j • s).toList
      have he : (w:Multiset A)=j • s := Multiset.coe_toList _
      refine ⟨w,?_,?_⟩
      · rw [← Multiset.coe_card,he,template_card_nsmul]
      · change templateDisplacement q (w:Multiset A) = _
        rw [he,templateDisplacement_nsmul]
    obtain ⟨w,hw,hd⟩ := hfeas n
    obtain ⟨v,hv,hd'⟩ := hfeas m
    have hsuper := endpointTotal_superadd q g (fun x i => (hg x i).1) (n*l) (m*l)
      0 (n • d) ((n+m) • d) ⟨w,hw,by simpa using hd⟩
      ⟨v,hv,by rw [hd',add_nsmul]⟩
    have htrans := endpointTotal_translate q g (fun x i => (hg x i).1) (m*l)
      (n • d) 0 (m • d) ⟨v,hv,by simpa using hd'⟩
    rw [zero_add,show m • d+n • d=(n+m) • d by rw [add_nsmul]; abel] at htrans
    rw [shiftField_iterate]
    change -endpointTotal q g ((n+m)*l) 0 ((n+m) • d) ≤
      -endpointTotal q g (n*l) 0 (n • d)-endpointTotal q (fun x => g (x+n • d)) (m*l) 0 (m • d)
    rw [htrans,add_mul]
    linarith
  have hmean : ∃ C : ℝ, ∀ n, -C*n ≤ ∫ g, F n g ∂μ := by
    refine ⟨B*l,?_⟩
    intro n
    have h := integral_mono_ae (integrable_const (-(B*(n*l:ℕ)))) (hi n)
      (hbound.mono fun _ h => (h n).1)
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,Nat.cast_mul] at h
    nlinarith
  obtain ⟨v,hvi,hvinv,hlim,hm⟩ := hX14 (shiftField d) hstat F hi hsub hmean
  refine ⟨v,hvi,hvinv,?_,hm⟩
  filter_upwards [hlim] with g hg
  have h := hg.neg.div_const (l:ℝ)
  convert h using 1
  funext n
  simp only [F,segmentAverage,neg_div,neg_neg,div_div,Nat.cast_mul,zero_add]
  rfl

/-- The fixed-endpoint limit without any ergodicity assumption. -/
theorem segment_limit_ae (μ : Measure (X → A → ℝ)) [IsProbabilityMeasure μ]
    (q : A → X) (s : Multiset A) (hs : templateDisplacement q s≠0)
    {B : ℝ} (hB : 0≤B) (hpay : ∀ᵐ g ∂μ, ∀ x i, 0≤g x i ∧ g x i≤B)
    (hstat : MeasurePreserving (shiftField (templateDisplacement q s)) μ μ)
    (hX14 : X14Subadditive μ) :
    ∃ v : (X → A → ℝ) → ℝ, ∀ᵐ g ∂μ, Tendsto (segmentAverage q g 0 s) atTop (𝓝 (v g)) := by
  obtain ⟨v,_,_,hlim,_⟩ := segment_limit_data_ae μ q s hs hB hpay hstat hX14
  exact ⟨fun g => -v g/s.card,hlim⟩

end
end FiniteRange.Games
