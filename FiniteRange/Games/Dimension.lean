import FiniteRange.Games.CounterLaw
import FiniteRange.Games.Percolation
import Mathlib.Data.Fintype.Pi

/-! ## C6: the fixed move arrays in every integer dimension d≥2 -/

namespace FiniteRange.Games.Counterexample

noncomputable section

def coordinateStep {d : ℕ} (i : Fin d) : Site d :=
  fun j => if j=i then 1 else 0

def firstCoordinate (n : ℕ) : Fin (n+2) := ⟨0, by omega⟩
def secondCoordinate (n : ℕ) : Fin (n+2) := ⟨1, by omega⟩

def planeJump (n : ℕ) (i : Bool) : Site (n+2) :=
  if i then coordinateStep (firstCoordinate n) else coordinateStep (secondCoordinate n)

def extraCoordinate {n : ℕ} (i : Fin n) : Fin (n+2) := ⟨i.val+2, by omega⟩

abbrev ExtraAction (n : ℕ) := Fin n × Bool

def extraJump {n : ℕ} (action : ExtraAction n) : Site (n+2) :=
  if action.2 then coordinateStep (extraCoordinate action.1) else -coordinateStep (extraCoordinate action.1)

/-- The original game on the plane, in its two integer basis coordinates.
This has four Max actions and eight Min actions. -/
def planarGame (ω : BondField (Site 2)) : Game (Site 2) Row Column :=
  game (planeJump 0) ω

/-- The extended game on the first two coordinates and the remaining n
coordinate directions. The extra row and columns preserve the values at
every sample and start, while supplying all additional signed steps. -/
def extendedGame (n : ℕ) (ω : BondField (Site (n+2))) :
    Game (Site (n+2)) (Option Row) (Column ⊕ ExtraAction n) :=
  (game (planeJump n) ω).pad (false,false,false) (fun x a => x+extraJump a)

theorem planarGame_iid (p : unitInterval) :
    IidSiteVectors (bondLaw (Site 2) p) (fun ω => (planarGame ω).reward) :=
  planar_iid_payoff (Site 2) p

theorem extendedGame_iid (n : ℕ) (p : unitInterval) :
    IidSiteVectors (bondLaw (Site (n+2)) p) (fun ω => (extendedGame n ω).reward) :=
  padded_iid_payoff p (planeJump n) (false,false,false) (fun x a => x+extraJump a)

theorem extendedGame_evaluation (n : ℕ) (ω : BondField (Site (n+2)))
    (rule : Rule) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) (k : ℕ) (x : Site (n+2)) :
    (extendedGame n ω).evaluation rule a b k x = (game (planeJump n) ω).evaluation rule a b k x :=
  (game (planeJump n) ω).pad_evaluation (false,false,false) (fun x a => x+extraJump a)
    Row.hold (game_hold (planeJump n) ω) rule ha b k x

theorem extendedGame_discount (n : ℕ) (ω : BondField (Site (n+2)))
    (rule : Rule) {rate : ℝ} (hr : 0 ≤ rate) (x : Site (n+2)) :
    (extendedGame n ω).discountValue rule rate x = (game (planeJump n) ω).discountValue rule rate x :=
  (game (planeJump n) ω).pad_discountValue (false,false,false) (fun x a => x+extraJump a)
    Row.hold (game_hold (planeJump n) ω) rule hr x

/-- The extended next-site rule is independent of all site indicators. -/
theorem extendedGame_fixed_moves (n : ℕ) (ω ω' : BondField (Site (n+2))) :
    (extendedGame n ω).next = (extendedGame n ω').next := by
  funext x i j
  cases i <;> cases j <;> rfl

theorem extendedGame_reward_range (n : ℕ) (ω : BondField (Site (n+2)))
    (x : Site (n+2)) (i : Option Row) (j : Column ⊕ ExtraAction n) :
    0 ≤ (extendedGame n ω).reward x i j ∧ (extendedGame n ω).reward x i j ≤ 1 := by
  cases i with
  | none => cases j <;> norm_num [extendedGame,Game.pad]
  | some i =>
    cases j with
    | inl j => exact payment_bounds ω x i j
    | inr _ => exact payment_bounds ω x i (false,false,false)

/-- Every signed step in the original two coordinates occurs in the array. -/
theorem extendedGame_plane_steps (n : ℕ) (ω : BondField (Site (n+2))) (i : Bool) (x : Site (n+2)) :
    (∃ row col, (extendedGame n ω).next x row col = x+planeJump n i) ∧
      (∃ row col, (extendedGame n ω).next x row col = x-planeJump n i) := by
  obtain ⟨⟨r,j,h⟩,⟨r',j',h'⟩⟩ := signed_planar_steps (planeJump n) i
  constructor
  · refine ⟨some r,.inl j,?_⟩
    change x+displacement (planeJump n) r j = x+planeJump n i
    rw [h]
  · refine ⟨some r',.inl j',?_⟩
    change x+displacement (planeJump n) r' j' = x-planeJump n i
    rw [h',sub_eq_add_neg]

/-- Every coordinate direction and its negative occur in the extended
array, in all d=n+2 dimensions. -/
theorem extendedGame_all_signed_steps (n : ℕ) (ω : BondField (Site (n+2)))
    (i : Fin (n+2)) (x : Site (n+2)) :
    (∃ row col, (extendedGame n ω).next x row col = x+coordinateStep i) ∧
      (∃ row col, (extendedGame n ω).next x row col = x-coordinateStep i) := by
  by_cases h₀ : i.val = 0
  · have he : i = firstCoordinate n := Fin.ext h₀
    subst i
    exact extendedGame_plane_steps n ω true x
  · by_cases h₁ : i.val = 1
    · have he : i = secondCoordinate n := Fin.ext h₁
      subst i
      exact extendedGame_plane_steps n ω false x
    · let j : Fin n := ⟨i.val-2, by omega⟩
      have hj : extraCoordinate j = i := Fin.ext (by dsimp [extraCoordinate,j]; omega)
      constructor
      · refine ⟨none,.inr (j,true),?_⟩
        change x+coordinateStep (extraCoordinate j) = x+coordinateStep i
        rw [hj]
      · refine ⟨none,.inr (j,false),?_⟩
        change x+-coordinateStep (extraCoordinate j) = x-coordinateStep i
        rw [hj,sub_eq_add_neg]

/-- In dimension two the unpadded four-by-eight array already contains
every signed coordinate step. -/
theorem planarGame_all_signed_steps (ω : BondField (Site 2)) (i : Fin 2) (x : Site 2) :
    (∃ row col, (planarGame ω).next x row col = x+coordinateStep i) ∧
      (∃ row col, (planarGame ω).next x row col = x-coordinateStep i) := by
  have he : i = firstCoordinate 0 ∨ i = secondCoordinate 0 := by
    by_cases h : i.val=0
    · exact Or.inl (Fin.ext h)
    · apply Or.inr
      apply Fin.ext
      change i.val = 1
      have hi := i.isLt
      omega
  obtain ⟨s,hs⟩ : ∃ s : Bool, planeJump 0 s = coordinateStep i := by
    rcases he with rfl | rfl
    · exact ⟨true,rfl⟩
    · exact ⟨false,rfl⟩
  obtain ⟨⟨r,j,h⟩,⟨r',j',h'⟩⟩ := signed_planar_steps (planeJump 0) s
  constructor
  · refine ⟨r,j,?_⟩
    change x+displacement (planeJump 0) r j = x+coordinateStep i
    rw [h,hs]
  · refine ⟨r',j',?_⟩
    change x+displacement (planeJump 0) r' j' = x-coordinateStep i
    rw [h',hs,sub_eq_add_neg]

end
end FiniteRange.Games.Counterexample
