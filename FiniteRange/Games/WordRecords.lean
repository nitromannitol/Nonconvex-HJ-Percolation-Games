import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! S3: deterministic projection onto an ordinary jump. Departures at the
running record height are distinct, and discarded ordinary departures are
charged to the deficit caused by exceptions. -/

namespace FiniteRange.Games

/-- An integer height increment along a deterministic word. True marks an
ordinary step; false marks an exceptional step. -/
abbrev HeightWord := List (Bool×ℤ)

def wordExceptions : HeightWord → ℕ
  | [] => 0
  | (r,_)::s => (if r then 0 else 1)+wordExceptions s

def missedDepartures : ℤ → HeightWord → ℕ
  | _, [] => 0
  | d, (r,v)::s =>
    (if r && d > 0 then 1 else 0)+missedDepartures (max 0 (d-v)) s

/-- Heights of ordinary departures at the running maximum. -/
def retainedHeights : ℤ → ℤ → HeightWord → List ℤ
  | _, _, [] => []
  | h, d, (r,v)::s =>
    let rest := retainedHeights (h+v) (max 0 (d-v)) s
    if r && d==0 then h::rest else rest

/-- The number of ordinary departures missed at a positive deficit is
bounded by the initial deficit plus C times the number of exceptions. -/
theorem missedDepartures_bound (s : HeightWord) {C : ℤ} (hC : 0 ≤ C)
    (hstep : ∀ a ∈ s, (a.1 = true → 1 ≤ a.2) ∧ (a.1 = false → -C ≤ a.2))
    (d : ℤ) (hd : 0 ≤ d) :
    (missedDepartures d s : ℤ) ≤ d+C*(wordExceptions s:ℤ) := by
  induction s generalizing d with
  | nil => simpa [missedDepartures,wordExceptions] using hd
  | cons a s ih =>
    obtain ⟨r,v⟩ := a
    have hs := hstep (r,v) (by simp)
    have hin := ih (fun a ha => hstep a (by simp [ha])) (max 0 (d-v)) (le_max_left _ _)
    cases r
    · simp [missedDepartures,wordExceptions,Nat.cast_add]
      have hv := hs.2 rfl
      have hm : max 0 (d-v) ≤ d+C := max_le (by omega) (by omega)
      nlinarith
    · simp [missedDepartures,wordExceptions,Nat.cast_add]
      have hv := hs.1 rfl
      by_cases h : 0 < d
      · simp [h]
        have hm : max 0 (d-v)+1 ≤ d := by omega
        linarith
      · have hd' : d=0 := by omega
        simp [hd']
        have hmax : max 0 (d-v) = 0 := max_eq_left (by omega)
        rw [hmax] at hin
        have hv' : 0 ≤ v := by exact le_trans (by norm_num : (0:ℤ) ≤ 1) hv
        simpa [hd',max_eq_left (neg_nonpos.mpr hv')] using hin

/-- Every retained departure has height at least the incoming running
maximum h+d. -/
theorem retainedHeights_ge (s : HeightWord) (h d : ℤ) (hd : 0 ≤ d) :
    ∀ a ∈ retainedHeights h d s, h+d ≤ a := by
  induction s generalizing h d with
  | nil => simp [retainedHeights]
  | cons a s ih =>
    obtain ⟨r,v⟩ := a
    have he : h+d ≤ h+v+max 0 (d-v) := by omega
    intro a ha
    simp only [retainedHeights] at ha
    split at ha
    · rename_i hrec
      have hd' : d=0 := by cases r <;> simp_all
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      · exact he.trans (ih _ _ (le_max_left _ _) a ha)
    · exact he.trans (ih _ _ (le_max_left _ _) a ha)

/-- Strictly increasing retained heights, since each retained ordinary
departure raises the running maximum by at least one. -/
theorem retainedHeights_strict (s : HeightWord) (hstep : ∀ a ∈ s, a.1=true → 1 ≤ a.2)
    (h d : ℤ) (hd : 0 ≤ d) :
    (retainedHeights h d s).Pairwise (· < ·) := by
  induction s generalizing h d with
  | nil => simp [retainedHeights]
  | cons a s ih =>
    obtain ⟨r,v⟩ := a
    have ht := ih (fun a ha => hstep a (by simp [ha])) (h+v) (max 0 (d-v)) (le_max_left _ _)
    simp only [retainedHeights]
    split
    · rename_i hrec
      rw [List.pairwise_cons]
      refine ⟨?_,ht⟩
      intro a ha
      have hr : r=true := by cases r <;> simp_all
      have hv := hstep (r,v) (by simp) hr
      have ha' := retainedHeights_ge s (h+v) (max 0 (d-v)) (le_max_left _ _) a ha
      omega
    · exact ht

end FiniteRange.Games
