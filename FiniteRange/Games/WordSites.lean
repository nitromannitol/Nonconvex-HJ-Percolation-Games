import FiniteRange.Games.WordRecords
import FiniteRange.Games.SeparatedLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! S3: recover the retained spatial departures from the integer height
word, split ordinary rewards into retained and missed summands, and charge
the missed summands to exceptional moves. -/

namespace FiniteRange.Games

noncomputable section

variable {X : Type*} [AddCommGroup X]

abbrev MoveWord (X : Type*) := List (Bool×X)

def heightWord (height : X →+ ℤ) (word : MoveWord X) : HeightWord :=
  word.map (fun a => (a.1,height a.2))

def ordinarySites : X → MoveWord X → List X
  | _,[] => []
  | x,(r,v)::w => if r then x::ordinarySites (x+v) w else ordinarySites (x+v) w

def recordSites (height : X →+ ℤ) : X → ℤ → MoveWord X → List X
  | _,_,[] => []
  | x,d,(r,v)::w =>
    let rest := recordSites height (x+v) (max 0 (d-height v)) w
    if r && d==0 then x::rest else rest

def missedSites (height : X →+ ℤ) : X → ℤ → MoveWord X → List X
  | _,_,[] => []
  | x,d,(r,v)::w =>
    let rest := missedSites height (x+v) (max 0 (d-height v)) w
    if r && d>0 then x::rest else rest

theorem recordSites_height (height : X →+ ℤ) (w : MoveWord X) (x : X) (d : ℤ) :
    (recordSites height x d w).map height = retainedHeights (height x) d (heightWord height w) := by
  induction w generalizing x d with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨r,v⟩ := a
    simp only [recordSites,heightWord,List.map_cons,retainedHeights]
    rw [← map_add]
    split <;> simp only [List.map_cons,ih,heightWord]

theorem missedSites_count (height : X →+ ℤ) (w : MoveWord X) (x : X) (d : ℤ) :
    (missedSites height x d w).length = missedDepartures d (heightWord height w) := by
  induction w generalizing x d with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨r,v⟩ := a
    simp only [missedSites,heightWord,List.map_cons,missedDepartures]
    split <;> simp_all [heightWord,Nat.add_comm]

theorem ordinary_sum_split (height : X →+ ℤ) (w : MoveWord X) (x : X) {d : ℤ}
    (hd : 0≤d) (A : X → ℝ) :
    ((ordinarySites x w).map A).sum =
      ((recordSites height x d w).map A).sum+((missedSites height x d w).map A).sum := by
  induction w generalizing x d with
  | nil => simp [ordinarySites,recordSites,missedSites]
  | cons a w ih =>
    obtain ⟨r,v⟩ := a
    have hi := ih (x+v) (d := max 0 (d-height v)) (le_max_left _ _)
    cases r
    · simpa [ordinarySites,recordSites,missedSites] using hi
    · by_cases h : d=0
      · subst d
        simp_all [ordinarySites,recordSites,missedSites,add_assoc]
      · have hpos : 0<d := lt_of_le_of_ne hd (Ne.symm h)
        simp [ordinarySites,recordSites,missedSites,h,hpos]
        linarith

theorem recordSites_strict (height : X →+ ℤ) (w : MoveWord X)
    (hstep : ∀ a ∈ w, a.1=true → 1≤height a.2) (x : X) (d : ℤ) (hd : 0≤d) :
    ((recordSites height x d w).map height).Pairwise (· < ·) := by
  rw [recordSites_height]
  apply retainedHeights_strict _ _ _ _ hd
  intro a ha hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact hstep b hb hr

theorem ordinary_sum_record_error (height : X →+ ℤ) (w : MoveWord X) (C : ℕ)
    (hstep : ∀ a ∈ w, (a.1=true → 1≤height a.2) ∧ (a.1=false → -(C:ℤ)≤height a.2))
    (x : X) (A : X → ℝ) {B : ℝ} (hB : 0≤B)
    (hbound : ∀ x, |A x|≤B) :
    |((ordinarySites x w).map A).sum-((recordSites height x 0 w).map A).sum| ≤
      B*C*wordExceptions (heightWord height w) := by
  have hstep' : ∀ a ∈ heightWord height w, (a.1=true → 1≤a.2) ∧ (a.1=false → -(C:ℤ)≤a.2) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact hstep b hb
  rw [ordinary_sum_split height w x (by norm_num : (0:ℤ)≤0) A,add_sub_cancel_left]
  have hsum (s : List X) : |(s.map A).sum| ≤ B*s.length := by
    induction s with
    | nil => simp
    | cons z s ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans (by
        have h := hbound z
        linarith)
  have hc := missedDepartures_bound (heightWord height w) (by positivity : 0≤(C:ℤ)) hstep' 0 le_rfl
  have hn : (missedSites height x 0 w).length ≤ C*wordExceptions (heightWord height w) := by
    rw [missedSites_count]
    have h' : (missedDepartures 0 (heightWord height w):ℤ) ≤
        ((C*wordExceptions (heightWord height w):ℕ):ℤ) := by
      push_cast
      simpa only [zero_add] using hc
    exact_mod_cast h'
  calc
    _ ≤ B*(missedSites height x 0 w).length := hsum _
    _ ≤ B*((C:ℝ)*wordExceptions (heightWord height w)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hB
    _ = _ := by ring

end
end FiniteRange.Games
