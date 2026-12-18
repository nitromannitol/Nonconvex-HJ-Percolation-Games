import FiniteRange.Games.CoinPlay
import FiniteRange.Games.RandomField
import FiniteRange.Games.Affine
import Mathlib.Dynamics.Ergodic.Ergodic

/-! O2 example. A uniformly random phase of the alternating 0/1 field
is stationary and ergodic for the unit translation. The single move
2 preserves parity, and both evaluations equal the local constant. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Classical ENNReal NNReal
namespace FiniteRange.Games
noncomputable section

def parityPhase (b : Bool) (x : ℤ) : ℝ :=
  if x%2=0 then (if b then 1 else 0) else (if b then 0 else 1)

def parityField (b : Bool) : PayoffField ℤ Unit Unit :=
  fun x _ _ => parityPhase b x

def parityShift (z : ℤ) (b : Bool) : Bool := if z%2=0 then b else !b

theorem parityField_measurable : Measurable parityField := measurable_of_finite _

theorem parityPhase_translate (b : Bool) (x z : ℤ) :
    parityPhase b (x+z)=parityPhase (parityShift z b) x := by
  by_cases hx : x%2=0 <;> by_cases hz : z%2=0
  · have hh : (x+z)%2=0 := by omega
    simp [parityPhase,parityShift,hx,hz,hh]
  · have hh : (x+z)%2≠0 := by omega
    cases b <;> simp [parityPhase,parityShift,hx,hz,hh]
  · have hh : (x+z)%2≠0 := by omega
    simp [parityPhase,parityShift,hx,hz,hh]
  · have hh : (x+z)%2=0 := by omega
    cases b <;> simp [parityPhase,parityShift,hx,hz,hh]

theorem fairCoin_flip : Measure.map Bool.not fairCoin=fairCoin := by
  let p : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  change Measure.map Bool.not (bernoulliMeasure true false p)=bernoulliMeasure true false p
  rw [map_bernoulliMeasure,Bool.not_true,Bool.not_false]
  have hs : unitInterval.symm p=p := by
    apply Subtype.ext
    norm_num [p,unitInterval.symm]
  simp [bernoulliMeasure_def,hs,add_comm]

theorem parityShift_preserving (z : ℤ) : MeasurePreserving (parityShift z) fairCoin fairCoin := by
  refine ⟨measurable_of_finite _,?_⟩
  by_cases hz : z%2=0
  · have he : parityShift z=id := by funext b; simp [parityShift,hz]
    rw [he,Measure.map_id]
  · have he : parityShift z=Bool.not := by funext b; simp [parityShift,hz]
    rw [he,fairCoin_flip]

theorem parityField_stationary : Stationary fairCoin parityField := by
  intro z
  have he : (fun b x => parityField b (x+z))=parityField ∘ parityShift z := by
    funext b x i j
    exact parityPhase_translate b x z
  rw [he,← Measure.map_map parityField_measurable (parityShift_preserving z).measurable,
    (parityShift_preserving z).map_eq]

theorem fairCoin_flip_ergodic : Ergodic Bool.not fairCoin := by
  refine ⟨⟨measurable_of_finite _,fairCoin_flip⟩,⟨?_⟩⟩
  intro S hS h
  have he (b : Bool) : (!b)∈S↔b∈S := by change b∈Bool.not⁻¹' S↔b∈S; rw [h]
  rw [eventuallyConst_set]
  by_cases h0 : false∈S
  · left
    have h1 : true∈S := (he false).mpr h0
    exact Eventually.of_forall fun b=>by cases b <;> assumption
  · right
    have h1 : true∉S := fun ht=>h0 ((he false).mp ht)
    exact Eventually.of_forall fun b=>by cases b <;> assumption

def parityFieldTranslate (z : ℤ) (f : PayoffField ℤ Unit Unit) : PayoffField ℤ Unit Unit :=
  fun x=>f (x+z)

theorem parityField_unit_ergodic : Ergodic (parityFieldTranslate 1) (fairCoin.map parityField) := by
  have hpres : MeasurePreserving parityField fairCoin (fairCoin.map parityField) := ⟨parityField_measurable,rfl⟩
  have hshift : Function.Semiconj parityField Bool.not (parityFieldTranslate 1) := by
    intro b
    funext x i j
    have he := parityPhase_translate b x 1
    simpa [parityField,parityFieldTranslate,parityShift] using he.symm
  exact hpres.ergodic_of_ergodic_semiconj fairCoin_flip_ergodic
    (measurable_pi_iff.mpr fun x => measurable_pi_apply (x+1)) hshift

/-- The move group is the even shifts. The invariant event that all
even sites have reward one has probability one half under the actual
field law, proving the distinction from unit-shift ergodicity. -/
theorem parityField_not_group_ergodic :
    ∃ E : Set (PayoffField ℤ Unit Unit), MeasurableSet E ∧
      (∀ z : ℤ, z%2=0 → parityFieldTranslate z ⁻¹' E=E) ∧
      (fairCoin.map parityField) E=1/2 := by
  let E : Set (PayoffField ℤ Unit Unit) := {F | ∀ k : ℤ, F (2*k) () ()=1}
  have hm : MeasurableSet E := by
    change MeasurableSet {F : PayoffField ℤ Unit Unit | ∀ k : ℤ, F (2*k) () ()=1}
    rw [show {F : PayoffField ℤ Unit Unit | ∀ k : ℤ, F (2*k) () ()=1}=
      ⋂ k : ℤ, {F | F (2*k) () ()=1} by ext; simp]
    apply MeasurableSet.iInter
    intro k
    have hf : Measurable (fun F : PayoffField ℤ Unit Unit => F (2*k) () ()) :=
      (measurable_pi_apply ()).comp ((measurable_pi_apply ()).comp (measurable_pi_apply (2*k:ℤ)))
    exact hf (measurableSet_singleton 1)
  refine ⟨E,hm,?_,?_⟩
  · intro z hz
    have he : z=2*(z/2) := by omega
    ext F
    change (∀ k : ℤ, F (2*k+z) () ()=1)↔(∀ k : ℤ, F (2*k) () ()=1)
    constructor
    · intro h k
      have hh := h (k-z/2)
      rw [show 2*(k-z/2)+z=2*k by linarith] at hh
      exact hh
    · intro h k
      have hh := h (k+z/2)
      rw [show 2*(k+z/2)=2*k+z by linarith] at hh
      exact hh
  · rw [Measure.map_apply parityField_measurable hm]
    have he : parityField⁻¹' E={true} := by
      ext b
      change (∀ k : ℤ, parityPhase b (2*k)=1)↔b=true
      constructor
      · intro h
        have hh := h 0
        cases b <;> simp [parityPhase] at hh ⊢
      · rintro rfl k
        have hk : (2*k)%2=0 := by omega
        simp [parityPhase,hk]
    rw [he]
    unfold fairCoin
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) (by simp) (by simp)]
    have hh : unitInterval.toNNReal (⟨1/2,by norm_num,by norm_num⟩ : unitInterval)=(1/2:ℝ≥0) := by
      apply Subtype.ext
      change (1/2:ℝ)=((1/2:ℝ≥0):ℝ)
      norm_cast
    rw [hh]
    norm_num

def parityGame (b : Bool) : Game ℤ Unit Unit :=
  latticeGame (fun _ _=>2) (parityField b)

theorem parityPhase_step (b : Bool) (x : ℤ) : parityPhase b (x+2)=parityPhase b x := by
  simpa [parityShift] using parityPhase_translate b x 2

theorem parityGame_evaluation (b : Bool) (rule : Rule) (a c : ℝ) (n : ℕ) (x : ℤ) :
    (parityGame b).evaluation rule a c n x=a*parityPhase b x*weightMass c n := by
  induction n generalizing x with
  | zero => simp [Game.evaluation,weightMass]
  | succ n ih =>
    change matrixValue rule (fun _ _ : Unit => a*parityPhase b x+c*(parityGame b).evaluation rule a c n (x+2))=_
    rw [ih,parityPhase_step,matrixValue_const,weightMass]
    ring

theorem parityGame_average (b : Bool) (rule : Rule) {n : ℕ} (hn : 0<n) (x : ℤ) :
    (parityGame b).average rule n x=parityPhase b x := by
  rw [Game.average,Game.total,parityGame_evaluation,weightMass_one]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

theorem parityPhase_range (b : Bool) (x : ℤ) : 0≤parityPhase b x ∧ parityPhase b x≤1 := by
  cases b <;> by_cases h : x%2=0 <;> simp [parityPhase,h]

theorem parityGame_discount (b : Bool) (rule : Rule) {r : ℝ} (hr : 0<r) (hr' : r≤1) (x : ℤ) :
    (parityGame b).discountValue rule r x=parityPhase b x := by
  have ht := (parityGame b).discount_tendsto rule hr hr' (show 0≤(1:ℝ) by norm_num)
    (fun x _ _ => by change |parityPhase b x|≤1; rw [abs_of_nonneg (parityPhase_range b x).1]; exact (parityPhase_range b x).2) x
  have he (n : ℕ) : (parityGame b).discountTrunc rule r n x=parityPhase b x*(1-(1-r)^n) := by
    rw [Game.discountTrunc,parityGame_evaluation,mul_comm r, mul_assoc,weightMass_discount]
  simp_rw [he] at ht
  have hl : Tendsto (fun n : ℕ => 1-(1-r)^n) atTop (𝓝 (1:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=1)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr') (by linarith))
  have h := hl.const_mul (parityPhase b x)
  simp only [sub_zero,mul_one] at h
  exact tendsto_nhds_unique ht h

theorem parityGame_distinct (b : Bool) (rule : Rule) {n : ℕ} (hn : 0<n) {r : ℝ} (hr : 0<r) (hr' : r≤1) :
    (parityGame b).average rule n 0≠(parityGame b).average rule n 1 ∧
      (parityGame b).discountValue rule r 0≠(parityGame b).discountValue rule r 1 := by
  rw [parityGame_average b rule hn,parityGame_average b rule hn,
    parityGame_discount b rule hr hr',parityGame_discount b rule hr hr']
  cases b <;> simp [parityPhase]

end
end FiniteRange.Games
