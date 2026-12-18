import FiniteRange.Games.Association
import FiniteRange.Games.CounterLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! ## C3: connection of the elementary association proof to the actual
Bernoulli product probability space, including events with finite supports.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace FiniteRange.Games.Counterexample

noncomputable section

def bitMass (p : ℝ) {n : ℕ} (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then p else 1-p

theorem bitExpectation_eq_sum (p : ℝ) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    bitExpectation p n f = ∑ ω, bitMass p ω * f ω := by
  classical
  induction n with
  | zero =>
    simp [bitExpectation,bitMass]
    congr 1
  | succ n ih =>
    rw [bitExpectation, ih, ih]
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, bitMass, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      if_true, Bool.false_eq_true, if_false, mul_assoc, Finset.mul_sum]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    ring

def bitLaw (p : unitInterval) (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.infinitePi (fun _ => bernoulliMeasure true false p)

instance bitLaw_probability (p : unitInterval) (n : ℕ) : IsProbabilityMeasure (bitLaw p n) := by
  unfold bitLaw
  infer_instance

theorem bitLaw_singleton (p : unitInterval) (n : ℕ) (ω : Fin n → Bool) :
    (bitLaw p n).real {ω} = bitMass (p:ℝ) ω := by
  classical
  unfold bitLaw bitMass
  rw [measureReal_def]
  rw [Measure.infinitePi_singleton, tprod_fintype, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : ω i <;>
    simp [bernoulliMeasure_def, Measure.add_apply, Measure.smul_apply]
-- The preceding computation uses directly the two singleton Bernoulli masses.

theorem bitExpectation_integral (p : unitInterval) (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    bitExpectation (p:ℝ) n f = ∫ ω, f ω ∂(bitLaw p n) := by
  rw [integral_countable Integrable.of_finite, tsum_fintype, bitExpectation_eq_sum]
  simp only [bitLaw_singleton, smul_eq_mul]

/-- A finite product event is increasing if membership is preserved on
changing any collection of closed bits to open. -/
def IncreasingEvent {Y : Type*} [Preorder Y] (E : Set Y) : Prop :=
  ∀ ⦃a b : Y⦄, a ≤ b → a ∈ E → b ∈ E

def DecreasingEvent {Y : Type*} [Preorder Y] (E : Set Y) : Prop :=
  ∀ ⦃a b : Y⦄, a ≤ b → b ∈ E → a ∈ E

theorem association_bitLaw (p : unitInterval) (n : ℕ) (E F : Set (Fin n → Bool))
    (hE : IncreasingEvent E) (hF : IncreasingEvent F) :
    (bitLaw p n).real E * (bitLaw p n).real F ≤ (bitLaw p n).real (E∩F) := by
  classical
  let f := E.indicator (fun _ => (1:ℝ))
  let g := F.indicator (fun _ => (1:ℝ))
  have hf : Monotone f := by
    intro a b hab
    by_cases ha : a ∈ E
    · have hb := hE hab ha
      simp [f,ha,hb]
    · by_cases hb : b ∈ E <;> simp [f,ha,hb]
  have hg : Monotone g := by
    intro a b hab
    by_cases ha : a ∈ F
    · have hb := hF hab ha
      simp [g,ha,hb]
    · by_cases hb : b ∈ F <;> simp [g,ha,hb]
  have h := association_increasing p.2.1 p.2.2 n f g hf hg
  have he : (fun ω => f ω*g ω) = (E∩F).indicator (fun _ => (1:ℝ)) := by
    funext ω
    by_cases hE : ω ∈ E <;> by_cases hF : ω ∈ F <;> simp [f,g,hE,hF]
  rw [he, bitExpectation_integral, bitExpectation_integral, bitExpectation_integral] at h
  unfold f g at h
  rw [integral_indicator_const (1:ℝ) (Set.toFinite E).measurableSet,
    integral_indicator_const (1:ℝ) (Set.toFinite F).measurableSet,
    integral_indicator_const (1:ℝ) (Set.toFinite (E∩F)).measurableSet] at h
  simpa only [smul_eq_mul,mul_one] using h

/-- A finite-support event on the actual independent bond space. -/
def ReadsOnly {X : Type*} (E : Set (BondField X)) (S : Finset (X×Bool)) : Prop :=
  ∀ ω ω', (∀ a ∈ S, ω a.1 a.2 = ω' a.1 a.2) → (ω ∈ E ↔ ω' ∈ E)

/-- Coordinate restriction of the actual bond law has the finite product law. -/
theorem project_bonds {X : Type*} (p : unitInterval) {n : ℕ}
    (e : Fin n → X×Bool) (he : Function.Injective e) :
    (bondLaw X p).map (fun ω i => ω (e i).1 (e i).2) = bitLaw p n := by
  have hind := (individualBond_independent X p).precomp he
  have hmeas (i : Fin n) : Measurable (fun ω : BondField X => ω (e i).1 (e i).2) :=
    (measurable_pi_apply (e i).2).comp (measurable_pi_apply (e i).1)
  have h := hind.map_fun_eq_infinitePi_map hmeas
  simpa only [individualBond_law,bitLaw] using h

end
end FiniteRange.Games.Counterexample

namespace FiniteRange.Games.Counterexample

noncomputable section
open MeasureTheory ProbabilityTheory

variable {X : Type*}

/-- Enumerate a finite support and fill its missing coordinates with false.
For a cylinder event the chosen filling outside the support is irrelevant. -/
def supportIndex (S : Finset (X×Bool)) : Fin S.card ≃ ↥S :=
  S.equivFin.symm

def supportProjection (S : Finset (X×Bool)) (ω : BondField X) : Fin S.card → Bool :=
  fun i => ω (supportIndex S i).1.1 (supportIndex S i).1.2

def supportFill (S : Finset (X×Bool)) (bits : Fin S.card → Bool) : BondField X := by
  classical
  exact fun x i => if h : (x,i) ∈ S then bits ((supportIndex S).symm ⟨(x,i),h⟩) else false

theorem supportFill_agrees (S : Finset (X×Bool)) (ω : BondField X) :
    ∀ a ∈ S, ω a.1 a.2 = supportFill S (supportProjection S ω) a.1 a.2 := by
  rintro ⟨x,i⟩ ha
  unfold supportFill supportProjection
  rw [dif_pos ha, Equiv.apply_symm_apply]

def supportEvent (S : Finset (X×Bool)) (E : Set (BondField X)) : Set (Fin S.card → Bool) :=
  supportFill S ⁻¹' E

theorem supportEvent_preimage (S : Finset (X×Bool)) {E : Set (BondField X)} (h : ReadsOnly E S) :
    supportProjection S ⁻¹' supportEvent S E = E := by
  ext ω
  exact (h ω (supportFill S (supportProjection S ω)) (supportFill_agrees S ω)).symm

theorem supportProjection_measurable (S : Finset (X×Bool)) :
    Measurable (supportProjection S) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply (supportIndex S i).1.2).comp
    (measurable_pi_apply (supportIndex S i).1.1)

theorem finiteSupport_measurable (S : Finset (X×Bool)) {E : Set (BondField X)} (h : ReadsOnly E S) :
    MeasurableSet E := by
  rw [← supportEvent_preimage S h]
  exact (supportProjection_measurable S) (Set.toFinite _).measurableSet

theorem supportProjection_law (S : Finset (X×Bool)) (p : unitInterval) :
    (bondLaw X p).map (supportProjection S) = bitLaw p S.card :=
  project_bonds p (fun i => (supportIndex S i).1)
    (Subtype.val_injective.comp (supportIndex S).injective)

theorem supportEvent_probability (S : Finset (X×Bool)) {E : Set (BondField X)}
    (h : ReadsOnly E S) (p : unitInterval) :
    (bitLaw p S.card).real (supportEvent S E) = (bondLaw X p).real E := by
  rw [measureReal_def,measureReal_def]
  rw [← supportProjection_law S p, Measure.map_apply (supportProjection_measurable S)
    (Set.toFinite _).measurableSet, supportEvent_preimage S h]

theorem supportFill_mono (S : Finset (X×Bool)) : Monotone (supportFill S) := by
  intro a b hab x i
  unfold supportFill
  split
  · exact hab _
  · exact le_rfl

theorem association_bondLaw_increasing (p : unitInterval) (S : Finset (X×Bool))
    (E F : Set (BondField X)) (hE : ReadsOnly E S) (hF : ReadsOnly F S)
    (hEinc : IncreasingEvent E) (hFinc : IncreasingEvent F) :
    (bondLaw X p).real E * (bondLaw X p).real F ≤ (bondLaw X p).real (E∩F) := by
  have hEF : ReadsOnly (E∩F) S := by
    intro ω ω' h
    exact and_congr (hE ω ω' h) (hF ω ω' h)
  have hEi : IncreasingEvent (supportEvent S E) := fun _ _ h ho => hEinc (supportFill_mono S h) ho
  have hFi : IncreasingEvent (supportEvent S F) := fun _ _ h ho => hFinc (supportFill_mono S h) ho
  have h := association_bitLaw p S.card (supportEvent S E) (supportEvent S F) hEi hFi
  rw [supportEvent_probability S hE p, supportEvent_probability S hF p,
    show supportEvent S E ∩ supportEvent S F = supportEvent S (E∩F) from rfl,
    supportEvent_probability S hEF p] at h
  exact h

end
end FiniteRange.Games.Counterexample
