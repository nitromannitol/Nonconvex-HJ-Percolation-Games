import FiniteRange.Games.CrossingLaw
import FiniteRange.Games.AssociationFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import FiniteRange.Games.Tests

/-! C3/C4: derive the two positive probability estimates from the specified
critical rectangle bounds, using the internal gluing and association proofs.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace FiniteRange.Games.Counterexample

noncomputable section

theorem verticalProb_widen (p : unitInterval) {l r r' b t : ℤ} (h : r ≤ r') :
    verticalProb p l r b t ≤ verticalProb p l r' b t := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨P,hP,hStrip⟩ := hω
  exact ⟨P,hP,fun s hs hs' => ⟨(hStrip s hs hs').1,(hStrip s hs hs').2.trans h⟩⟩

theorem horizontalProb_narrow (p : unitInterval) {l r r' b t : ℤ}
    (h₁ : l ≤ r) (h₂ : r ≤ r') :
    horizontalProb p l r' b t true ≤ horizontalProb p l r b t true := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  obtain ⟨s,e,hs,hse,he,P,hP,hStrip,hends⟩ := hω
  have hends' : transverse (P.pos s) = l ∧ transverse (P.pos e) = r' := hends
  have h := horizontal_right_of_path P hP hse h₁ hends'.1.le (h₂.trans hends'.2.symm.le)
  exact horizontal_enlarge_time h hs he

theorem verticalProb_translate (p : unitInterval) (a b W H : ℤ) (he : Even (a+b)) :
    verticalProb p a (a+W) b (b+H) = verticalProb p 0 W 0 H := by
  obtain ⟨ha,hb⟩ := parityShift_coordinates a b he
  have h := verticalProb_shift p (parityShift a b) 0 W 0 H
  rw [ha,hb] at h
  simpa [add_comm] using h

theorem horizontalProb_translate (p : unitInterval) (a b W H : ℤ) (dir : Bool)
    (he : Even (a+b)) :
    horizontalProb p a (a+W) b (b+H) dir = horizontalProb p 0 W 0 H dir := by
  obtain ⟨ha,hb⟩ := parityShift_coordinates a b he
  have h := horizontalProb_shift p (parityShift a b) 0 W 0 H dir
  rw [ha,hb] at h
  simpa [add_comm] using h

theorem horizontalProb_reverse (p : unitInterval) (W H : ℤ) (hW : Even W) :
    horizontalProb p 0 W 0 H false = horizontalProb p 0 W 0 H true := by
  have hf := horizontalProb_flip p 0 W 0 H true
  simp only [neg_zero,Bool.not_true] at hf
  have ht := horizontalProb_translate p (-W) 0 W H false (by simpa using hW.neg)
  simp only [neg_add_cancel,zero_add] at ht
  exact ht.symm.trans hf

/-- Events of the N+1 vertical rectangles and the two connectors in each
of the N successive overlap intervals. -/
def stackEvent (W m : ℤ) (N : ℕ) : Fin (N+1) ⊕ (Fin N×Bool) → Set (BondField PlaneSite)
  | .inl i => {ω | VerticalCross ω 0 W ((i:ℤ)*m) (((i:ℤ)+3)*m)}
  | .inr ij => {ω | HorizontalCross ω 0 W (((ij.1:ℤ)+1)*m) (((ij.1:ℤ)+2)*m) ij.2}

def stackSupport (W m : ℤ) (N : ℕ) : Fin (N+1) ⊕ (Fin N×Bool) → Finset (PlaneSite×Bool)
  | .inl i => rectangleSupport 0 W ((i:ℤ)*m) (((i:ℤ)+3)*m)
  | .inr ij => rectangleSupport 0 W (((ij.1:ℤ)+1)*m) (((ij.1:ℤ)+2)*m)

theorem stackEvent_reads (W m : ℤ) (N : ℕ) (i : Fin (N+1) ⊕ (Fin N×Bool)) :
    ReadsOnly (stackEvent W m N i) (stackSupport W m N i) := by
  cases i with
  | inl i => exact vertical_readsOnly _ _ _ _
  | inr ij => exact horizontal_readsOnly _ _ _ _ _

theorem stackEvent_increasing (W m : ℤ) (N : ℕ) (i : Fin (N+1) ⊕ (Fin N×Bool)) :
    IncreasingEvent (stackEvent W m N i) := by
  cases i with
  | inl i => exact vertical_increasing _ _ _ _
  | inr ij => exact horizontal_increasing _ _ _ _ _

/-- The tall-rectangle lower bound V(W,(N+3)m)≥c^(3N+1). For
C=N+3 the exponent is exactly 3C-8 in C3. -/
theorem verticalProb_stack (p : unitInterval) (W m : ℤ) (hm : 0 ≤ m)
    (hmEven : Even m) (hWEven : Even W) (N : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hV : c ≤ verticalProb p 0 W 0 (3*m))
    (hH : c ≤ horizontalProb p 0 W 0 m true) :
    c^(3*N+1) ≤ verticalProb p 0 W 0 (((N:ℤ)+3)*m) := by
  classical
  let I := Fin (N+1) ⊕ (Fin N×Bool)
  let S : Finset (PlaneSite×Bool) := (Finset.univ : Finset I).biUnion (stackSupport W m N)
  have hreads : ∀ i ∈ (Finset.univ : Finset I), ReadsOnly (stackEvent W m N i) S :=
    fun i hi => (stackEvent_reads W m N i).mono (fun z hz => Finset.mem_biUnion.mpr ⟨i,hi,hz⟩)
  have hbase : ∀ i : I, c ≤ (bondLaw PlaneSite p).real (stackEvent W m N i) := by
    intro i
    cases i with
    | inl i =>
      change c ≤ verticalProb p 0 W ((i:ℤ)*m) (((i:ℤ)+3)*m)
      have htr := verticalProb_translate p 0 ((i:ℤ)*m) W (3*m)
        (by simpa using hmEven.mul_left (i:ℤ))
      have he : (i:ℤ)*m+3*m = ((i:ℤ)+3)*m := by ring
      rw [zero_add,he] at htr
      exact hV.trans_eq htr.symm
    | inr ij =>
      obtain ⟨i,dir⟩ := ij
      change c ≤ horizontalProb p 0 W (((i:ℤ)+1)*m) (((i:ℤ)+2)*m) dir
      have htr := horizontalProb_translate p 0 (((i:ℤ)+1)*m) W m dir
        (by simpa using hmEven.mul_left ((i:ℤ)+1))
      have he : ((i:ℤ)+1)*m+m = ((i:ℤ)+2)*m := by ring
      rw [zero_add,he] at htr
      cases dir
      · rw [htr,horizontalProb_reverse p W m hWEven]
        exact hH
      · exact hH.trans_eq htr.symm
  have hassoc := finite_association_increasing p S (stackEvent W m N) Finset.univ hreads
    (fun i _ => stackEvent_increasing W m N i)
  have hprod : c^(3*N+1) ≤ ∏ i ∈ (Finset.univ : Finset I), (bondLaw PlaneSite p).real (stackEvent W m N i) := by
    have h := Finset.prod_le_prod (fun _ (_ : _ ∈ (Finset.univ : Finset I)) => hc)
      (fun i (_ : i ∈ (Finset.univ : Finset I)) => hbase i)
    rw [Finset.prod_const,Finset.card_univ] at h
    simpa [I,Fintype.card_sum,Fintype.card_prod,show N+1+N*2 = 3*N+1 by omega] using h
  apply hprod.trans (hassoc.trans (measureReal_mono ?_))
  intro ω hω
  simp only [Set.mem_iInter,Finset.mem_univ,forall_const] at hω
  apply vertical_stack ω 0 W m hm N
  · intro i hi
    exact hω (.inl ⟨i,by omega⟩)
  · intro i hi dir
    exact hω (.inr (⟨i,hi⟩,dir))

/-- The exact forms of the external critical rectangle estimates used in
this project. The only uses of these records are probability inputs for
the concrete Bernoulli crossing events above. -/
structure X10CriticalRectangles (p : unitInterval) (w : ℕ → ℕ) : Prop where
  width_tendsto : Filter.Tendsto w Filter.atTop Filter.atTop
  lower : ∃ c > 0, ∀ᶠ m in Filter.atTop,
    c ≤ horizontalProb p 0 (3*(w m:ℤ)) 0 (m:ℤ) true ∧
    c ≤ verticalProb p 0 (w m:ℤ) 0 (3*(m:ℤ)) ∧
    verticalProb p 0 (3*(w m:ℤ)) 0 (m:ℤ) ≤ 1-c

/-- X12 is used only for fixed integer aspect factors L+2. -/
def X12CrossingUpper (p : unitInterval) (w : ℕ → ℕ) : Prop :=
  ∀ A : ℕ, 1 < A → ∃ c > 0, ∀ᶠ m in Filter.atTop,
    horizontalProb p 0 (w m:ℤ) 0 ((A:ℤ)*m) true ≤ 1-c

/-- X13 is used only for the spatial nonuniformity claims. -/
def X13SublinearWidth (w : ℕ → ℕ) : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ m in Filter.atTop, c*(w m:ℝ) ≤ (m:ℝ)^(1-ε)

end
end FiniteRange.Games.Counterexample
