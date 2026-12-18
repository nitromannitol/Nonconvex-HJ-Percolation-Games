import FiniteRange.Games.InterruptedRecords
import FiniteRange.Games.FinitePacking
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

/-! O4: successive positive record increases have separated endpoint
heights. A finite marked collection contains a fixed positive fraction
of spatially separated block departure sites. -/

open scoped Classical

namespace FiniteRange.Games

noncomputable section

theorem endpointRecord_mono (h : ℕ→ℝ) : Monotone (endpointRecord h) :=
  monotone_nat_of_le_succ fun n => le_max_left _ _

theorem endpointRecord_eq_end (h : ℕ→ℝ) {b : ℝ} (hb : 0<b) (i : ℕ)
    (hi : b≤endpointRecord h (i+1)-endpointRecord h i) : endpointRecord h (i+1)=h (i+1) := by
  change max (endpointRecord h i) (h (i+1))=h (i+1)
  by_contra! hne
  have hlt : h (i+1)<endpointRecord h i := by
    by_contra! h
    exact hne (max_eq_right h)
  have he : endpointRecord h (i+1)=endpointRecord h i := max_eq_left hlt.le
  rw [he,sub_self] at hi
  linarith

theorem fast_record_values (h : ℕ→ℝ) {b : ℝ} (hb : 0<b) {i j : ℕ} (hij : i<j)
    (hi : b≤endpointRecord h (i+1)-endpointRecord h i)
    (hj : b≤endpointRecord h (j+1)-endpointRecord h j) : b≤h (j+1)-h (i+1) := by
  have hmono := endpointRecord_mono h (show i+1≤j by omega)
  rw [endpointRecord_eq_end h hb i hi] at hmono
  rw [endpointRecord_eq_end h hb j hj] at hj
  linarith only [hmono,hj]

/-- The near relation may be geometric. Only a uniform bound on the
height difference for near starts is used to count their record bins. -/
theorem fast_record_packing (h : ℕ→ℝ) (S : Finset ℕ) (near : ℕ→ℕ→Prop)
    {b W R : ℝ} (hb : 0<b) (hW : ∀ i∈S, |h (i+1)-h i|≤W)
    (hfast : ∀ i∈S, b≤endpointRecord h (i+1)-endpointRecord h i)
    (hself : ∀ i, near i i) (hsymm : ∀ i j, near i j → near j i)
    (hnear : ∀ i∈S, ∀ j∈S, near i j → |h i-h j|≤R)
    (K : ℕ) (hK : R+2*W≤K*b) :
    ∃ T : Finset ℕ, T⊆S ∧ (∀ i∈T, ∀ j∈T, i≠j → ¬near i j) ∧
      S.card≤(2*K+3)*T.card := by
  classical
  let bin := fun i : ℕ => ⌊h (i+1)/b⌋
  have hbin (i j : ℕ) (hi : i∈S) (hj : j∈S) (hij : i<j) : bin i<bin j := by
    have hsep := fast_record_values h hb hij (hfast i hi) (hfast j hj)
    have hdiv : h (i+1)/b+1≤h (j+1)/b := by
      apply (le_div_iff₀ hb).mpr
      field_simp
      linarith only [hsep]
    have hf₁ := Int.floor_le (h (i+1)/b)
    have hf₂ := Int.lt_floor_add_one (h (j+1)/b)
    change (bin i:ℝ)≤h (i+1)/b at hf₁
    change h (j+1)/b<(bin j:ℝ)+1 at hf₂
    have hh : (bin i:ℝ)<bin j := by linarith only [hdiv,hf₁,hf₂]
    exact_mod_cast hh
  have hinj : Set.InjOn bin (S:Set ℕ) := by
    intro i hi j hj hij
    rcases lt_trichotomy i j with h|rfl|h
    · exact ((ne_of_lt (hbin i j hi hj h)) hij).elim
    · rfl
    · exact ((ne_of_gt (hbin j i hj hi h)) hij).elim
  apply finite_packing S near hself hsymm (2*K+3)
  intro i hi
  let U := S.filter (near i)
  have hU : (U.image bin).card=U.card := Finset.card_image_of_injOn (fun j hj j' hj' he =>
    hinj (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj').1 he)
  let C := Finset.Icc (bin i-(K+1:ℕ)) (bin i+(K+1:ℕ))
  have hsub : U.image bin⊆C := by
    rintro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj',hnear'⟩ := Finset.mem_filter.mp hj
    have h₁ := hW i hi
    have h₂ := hW j hj'
    have h₃ := hnear i hi j hj' hnear'
    have ht := abs_add_le (h (j+1)-h j) (h j-h i)
    rw [sub_add_sub_cancel] at ht
    have ht' := abs_sub (h (j+1)-h i) (h (i+1)-h i)
    have he : h (j+1)-h i-(h (i+1)-h i)=h (j+1)-h (i+1) := by ring
    rw [he] at ht'
    have hbnd : |h (j+1)-h (i+1)|≤K*b := by
      rw [abs_sub_comm] at h₃
      exact ht'.trans (by linarith only [ht,h₁,h₂,h₃,hK])
    have hbnd' : |h (j+1)/b-h (i+1)/b|≤K := by
      rw [← sub_div,abs_div,abs_of_pos hb,div_le_iff₀ hb]
      exact hbnd
    have hjl := Int.floor_le (h (j+1)/b)
    have hju := Int.lt_floor_add_one (h (j+1)/b)
    have hil := Int.floor_le (h (i+1)/b)
    have hiu := Int.lt_floor_add_one (h (i+1)/b)
    change (bin j:ℝ)≤h (j+1)/b at hjl
    change h (j+1)/b<(bin j:ℝ)+1 at hju
    change (bin i:ℝ)≤h (i+1)/b at hil
    change h (i+1)/b<(bin i:ℝ)+1 at hiu
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (bin i:ℝ)-((K+1:ℕ):ℝ)≤bin j by push_cast; linarith only [(abs_le.mp hbnd').1,hju,hil])
    · exact_mod_cast (show (bin j:ℝ)≤(bin i:ℝ)+((K+1:ℕ):ℝ) by push_cast; linarith only [(abs_le.mp hbnd').2,hiu,hjl])
  have hC : C.card=2*K+3 := by
    unfold C
    rw [Int.card_Icc]
    omega
  rw [← hU,← hC]
  exact Finset.card_le_card hsub

end
end FiniteRange.Games
