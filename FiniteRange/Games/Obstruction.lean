import FiniteRange.Games.Dimension
import FiniteRange.Games.Steering

/-! C7: fixed array obstructions to either player's forced visits.
These hold for all fields, all announcement orders, and the fair coin. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [DecidableEq X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- A single fixed Max action keeps the state in a target-free set, under
every observed order. Consequently the worst-case truncated hitting
cost is at least the horizon. -/
theorem hitCost_invariant (G : Game X I J) (rule : Rule) (S : Set X) (target : X)
    (ht : target ∉ S) (i : I) (hclosed : ∀ x ∈ S, ∀ j, G.next x i j ∈ S)
    (n : ℕ) (x : X) (hx : x ∈ S) : (n:ℝ) ≤ G.hitCost rule target n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [G.hitCost_succ rule (show x ≠ target by rintro rfl; exact ht hx)]
    have hm : (n:ℝ) ≤ matrixValue rule (fun i j => G.hitCost rule target n (G.next x i j)) :=
      (le_finiteMin _ _ (fun j => ih _ (hclosed x hx j))).trans (row_le_matrixValue rule (fun i j => G.hitCost rule target n (G.next x i j)) i)
    push_cast
    linarith

theorem not_visitBound_invariant (G : Game X I J) (rule : Rule) (S : Set X) (target : X)
    (ht : target ∉ S) (i : I) (hclosed : ∀ x ∈ S, ∀ j, G.next x i j ∈ S)
    (x : X) (hx : x ∈ S) (C : ℝ) : ¬ G.MinVisitBound rule x target C := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact (not_lt_of_ge ((G.hitCost_invariant rule S target ht i hclosed n x hx).trans (h n))) hn

end Game

namespace Counterexample

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

theorem game_min_cannot_visit (u : Bool → X) (ω : BondField X) (rule : Rule)
    {x target : X} (hne : x ≠ target) (C : ℝ) :
    ¬ (game u ω).MinVisitBound rule x target C := by
  apply (game u ω).not_visitBound_invariant rule {x} target (by simpa [eq_comm] using hne) Row.hold
  · intro y hy j
    simpa [game,latticeGame,displacement] using hy
  · simp

theorem game_max_cannot_descend (u : Bool → X) (ω : BondField X) (height : X →+ ℤ)
    (hu : ∀ i, 0 ≤ height (u i)) (rule : Rule) {x target : X}
    (ht : height target < height x) (C : ℝ) :
    ¬ (game u ω).reflect.MinVisitBound rule.reflect x target C := by
  apply (game u ω).reflect.not_visitBound_invariant rule.reflect
    {z | height x ≤ height z} target (by exact not_le.mpr ht) (false,true,true)
  · intro y hy i
    change height x ≤ height ((game u ω).next y i (false,true,true))
    change height x ≤ height y at hy
    cases i with
    | hold => simpa [game,latticeGame,displacement] using hy
    | search =>
      change height x ≤ height (y+u false)
      rw [map_add]
      linarith [hu false]
    | descend i =>
      cases i <;> simpa [game,latticeGame,displacement,Column.reply] using hy
  · exact (show height x ≤ height x from le_rfl)

theorem extended_min_cannot_visit (n : ℕ) (ω : BondField (Site (n+2))) (rule : Rule)
    {x target : Site (n+2)} (hne : x ≠ target) (C : ℝ) :
    ¬ (extendedGame n ω).MinVisitBound rule x target C := by
  apply (extendedGame n ω).not_visitBound_invariant rule {x} target
    (by simpa [eq_comm] using hne) (some Row.hold)
  · intro y hy j
    cases j <;> simpa [extendedGame,Game.pad,game,latticeGame,displacement] using hy
  · simp

def extendedHeight (n : ℕ) : Site (n+2) →+ ℤ where
  toFun x := x (firstCoordinate n)+x (secondCoordinate n)
  map_zero' := by simp
  map_add' x y := by simp; ring

theorem extended_max_cannot_descend (n : ℕ) (ω : BondField (Site (n+2)))
    (rule : Rule) {x target : Site (n+2)}
    (ht : extendedHeight n target < extendedHeight n x) (C : ℝ) :
    ¬ (extendedGame n ω).reflect.MinVisitBound rule.reflect x target C := by
  apply (extendedGame n ω).reflect.not_visitBound_invariant rule.reflect
    {z | extendedHeight n x ≤ extendedHeight n z} target (by exact not_le.mpr ht)
    (Sum.inl (false,true,true))
  · intro y hy i
    change extendedHeight n x ≤ extendedHeight n y at hy
    cases i with
    | none => simpa [Game.reflect,extendedGame,Game.pad] using hy
    | some i =>
      cases i with
      | hold => simpa [Game.reflect,extendedGame,Game.pad,game,latticeGame,displacement] using hy
      | search =>
        change extendedHeight n x ≤ extendedHeight n (y+planeJump n false)
        rw [map_add]
        have hp : 0 ≤ extendedHeight n (planeJump n false) := by
          change 0 ≤ (coordinateStep (secondCoordinate n) (firstCoordinate n)) +
            (coordinateStep (secondCoordinate n) (secondCoordinate n))
          simp only [coordinateStep,if_pos rfl]
          split <;> omega
        linarith
      | descend i =>
        cases i <;> simpa [Game.reflect,extendedGame,Game.pad,game,latticeGame,displacement,Column.reply] using hy
  · exact (show extendedHeight n x ≤ extendedHeight n x from le_rfl)

end Counterexample
end
end FiniteRange.Games
