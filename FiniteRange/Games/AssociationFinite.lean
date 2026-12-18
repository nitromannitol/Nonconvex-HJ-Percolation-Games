import FiniteRange.Games.AssociationLaw
import Mathlib.MeasureTheory.Measure.Real

/-! C3/C4: intersection estimates for increasing events and for decreasing
events with finite bond support on the actual product field. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace FiniteRange.Games.Counterexample

noncomputable section

variable {X : Type*}

theorem ReadsOnly.mono {E : Set (BondField X)} {S T : Finset (X×Bool)}
    (h : ReadsOnly E S) (hST : S ⊆ T) : ReadsOnly E T :=
  fun ω ω' heq => h ω ω' (fun z hz => heq z (hST hz))

theorem ReadsOnly.compl {E : Set (BondField X)} {S : Finset (X×Bool)}
    (h : ReadsOnly E S) : ReadsOnly Eᶜ S :=
  fun ω ω' heq => not_congr (h ω ω' heq)

theorem ReadsOnly.inter {E F : Set (BondField X)} {S : Finset (X×Bool)}
    (hE : ReadsOnly E S) (hF : ReadsOnly F S) : ReadsOnly (E∩F) S :=
  fun ω ω' heq => and_congr (hE ω ω' heq) (hF ω ω' heq)

theorem association_bondLaw_decreasing (p : unitInterval) (S : Finset (X×Bool))
    (E F : Set (BondField X)) (hE : ReadsOnly E S) (hF : ReadsOnly F S)
    (hEdec : DecreasingEvent E) (hFdec : DecreasingEvent F) :
    (bondLaw X p).real E * (bondLaw X p).real F ≤ (bondLaw X p).real (E∩F) := by
  have hEinc : IncreasingEvent Eᶜ := fun a b h ha hb => ha (hEdec h hb)
  have hFinc : IncreasingEvent Fᶜ := fun a b h ha hb => ha (hFdec h hb)
  have h := association_bondLaw_increasing p S Eᶜ Fᶜ hE.compl hF.compl hEinc hFinc
  have hmE := finiteSupport_measurable S hE
  have hmF := finiteSupport_measurable S hF
  rw [← compl_union,probReal_compl_eq_one_sub hmE,probReal_compl_eq_one_sub hmF,
    probReal_compl_eq_one_sub (hmE.union hmF)] at h
  have hsum := measureReal_union_add_inter (μ := bondLaw X p) (s := E) hmF
  nlinarith only [h,hsum]

theorem finite_association_increasing {I : Type*} (p : unitInterval) (S : Finset (X×Bool))
    (E : I → Set (BondField X)) (t : Finset I)
    (hreads : ∀ i ∈ t, ReadsOnly (E i) S) (hinc : ∀ i ∈ t, IncreasingEvent (E i)) :
    ∏ i ∈ t, (bondLaw X p).real (E i) ≤ (bondLaw X p).real (⋂ i ∈ t, E i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hreadt : ∀ j ∈ t, ReadsOnly (E j) S := fun j hj => hreads j (Finset.mem_insert_of_mem hj)
    have hinct : ∀ j ∈ t, IncreasingEvent (E j) := fun j hj => hinc j (Finset.mem_insert_of_mem hj)
    have hreadsInter : ReadsOnly (⋂ j ∈ t, E j) S := by
      intro ω ω' h
      simp only [mem_iInter]
      constructor
      · intro hω j hj
        exact (hreadt j hj ω ω' h).mp (hω j hj)
      · intro hω j hj
        exact (hreadt j hj ω ω' h).mpr (hω j hj)
    have hincInter : IncreasingEvent (⋂ j ∈ t, E j) := by
      intro ω ω' h hω
      simp only [mem_iInter] at hω ⊢
      exact fun j hj => hinct j hj h (hω j hj)
    rw [Finset.prod_insert hi,Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hreadt hinct) measureReal_nonneg).trans
      (association_bondLaw_increasing p S _ _ (hreads i (Finset.mem_insert_self _ _)) hreadsInter
        (hinc i (Finset.mem_insert_self _ _)) hincInter)

theorem finite_association_decreasing {I : Type*} (p : unitInterval) (S : Finset (X×Bool))
    (E : I → Set (BondField X)) (t : Finset I)
    (hreads : ∀ i ∈ t, ReadsOnly (E i) S) (hdec : ∀ i ∈ t, DecreasingEvent (E i)) :
    ∏ i ∈ t, (bondLaw X p).real (E i) ≤ (bondLaw X p).real (⋂ i ∈ t, E i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hreadt : ∀ j ∈ t, ReadsOnly (E j) S := fun j hj => hreads j (Finset.mem_insert_of_mem hj)
    have hdect : ∀ j ∈ t, DecreasingEvent (E j) := fun j hj => hdec j (Finset.mem_insert_of_mem hj)
    have hreadsInter : ReadsOnly (⋂ j ∈ t, E j) S := by
      intro ω ω' h
      simp only [mem_iInter]
      constructor
      · intro hω j hj
        exact (hreadt j hj ω ω' h).mp (hω j hj)
      · intro hω j hj
        exact (hreadt j hj ω ω' h).mpr (hω j hj)
    have hdecInter : DecreasingEvent (⋂ j ∈ t, E j) := by
      intro ω ω' h hω
      simp only [mem_iInter] at hω ⊢
      exact fun j hj => hdect j hj h (hω j hj)
    rw [Finset.prod_insert hi,Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hreadt hdect) measureReal_nonneg).trans
      (association_bondLaw_decreasing p S _ _ (hreads i (Finset.mem_insert_self _ _)) hreadsInter
        (hdec i (Finset.mem_insert_self _ _)) hdecInter)

end
end FiniteRange.Games.Counterexample
