import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! O4: if each site can be close to at most K members of a finite
set, a separated subset has at least a K-th of its cardinality. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

variable {A : Type*}

theorem finite_packing (S : Finset A) (near : A→A→Prop)
    (hself : ∀ a, near a a) (hsymm : ∀ a b, near a b → near b a)
    (K : ℕ) (hcard : ∀ a∈S, (S.filter (near a)).card≤K) :
    ∃ T : Finset A, T⊆S ∧ (∀ a∈T, ∀ b∈T, a≠b → ¬near a b) ∧ S.card≤K*T.card := by
  classical
  let Sep : Finset A → Prop := fun T => ∀ a∈T, ∀ b∈T, a≠b → ¬near a b
  letI : DecidablePred Sep := Classical.decPred _
  let C := S.powerset.filter Sep
  have he : ∅∈C := by simp [C,Sep]
  let N := C.image Finset.card
  have hN : N.Nonempty := ⟨0,Finset.mem_image.mpr ⟨∅,he,rfl⟩⟩
  obtain ⟨T,hT,ht⟩ := Finset.mem_image.mp (Finset.max'_mem N hN)
  have hparts : T∈S.powerset ∧ Sep T := Finset.mem_filter.mp hT
  have hTsub := Finset.mem_powerset.mp hparts.1
  have hsep : ∀ a∈T, ∀ b∈T, a≠b → ¬near a b := hparts.2
  have hcover : S⊆T.biUnion (fun a => S.filter (near a)) := by
    intro a ha
    by_contra! hn
    have hfar (b : A) (hb : b∈T) : ¬near b a := fun h => hn (Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨ha,h⟩⟩)
    have hnot : a∉T := fun h => hfar a h (hself a)
    have hnew : insert a T∈C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (by intro b hb; rcases Finset.mem_insert.mp hb with rfl|hb; exact ha; exact hTsub hb),?_⟩
      intro b hb c hc hne hbc
      rcases Finset.mem_insert.mp hb with hb'|hb'
      · subst b
        rcases Finset.mem_insert.mp hc with hc'|hc'
        · exact hne hc'.symm
        · exact hfar c hc' (hsymm _ _ hbc)
      · rcases Finset.mem_insert.mp hc with hc'|hc'
        · subst c
          exact hfar b hb' hbc
        · exact hsep b hb' c hc' hne hbc
    have hmax := Finset.le_max' N (insert a T).card (Finset.mem_image.mpr ⟨insert a T,hnew,rfl⟩)
    have hle : T.card+1≤N.max' hN := (Finset.card_insert_of_notMem hnot).symm.le.trans hmax
    omega
  refine ⟨T,hTsub,hsep,?_⟩
  calc
    S.card≤(T.biUnion (fun a => S.filter (near a))).card := Finset.card_le_card hcover
    _≤∑ a∈T,(S.filter (near a)).card := Finset.card_biUnion_le
    _≤∑ _a∈T,K := Finset.sum_le_sum fun a ha => hcard a (hTsub ha)
    _=K*T.card := by simp [mul_comm]

end
end FiniteRange.Games
