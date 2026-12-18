import FiniteRange.Games.Assembly.CooperativeTravel
import FiniteRange.Games.SeparatedRank

/-! C6. The stay row precludes separation and unilateral Min travel.
A single original column blocks both descents, including after padding. -/
namespace FiniteRange.Games.Counterexample
noncomputable section
variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {n : ℕ}

def travelHeight (x : Site (n+2)) := x (firstCoordinate n)+x (secondCoordinate n)

def TravelProperties (G : Game (Site (n+2)) I J) : Prop :=
  (∀ x y, G.Travel x (latticeLength x y) y) ∧
  (∀ rule x y C, x≠y → ¬G.ForcesMinVisit rule x y C) ∧
  (∀ rule x y C, travelHeight y<travelHeight x → ¬G.ForcesMaxVisit rule x y C) ∧
  ∀ u v : Site (n+2), LinearIndependent ℝ (separatedAxes u v) →
    ¬∀ x i j, ∃ s t, G.next x i j=x+separatedMoves u v s t

theorem travel_of_barriers (G : Game (Site (n+2)) I J)
    (hs : ∀ i x, (∃ a b, G.next x a b=x+coordinateStep i) ∧
      (∃ a b, G.next x a b=x-coordinateStep i))
    (i : I) (hh : ∀ x j, G.next x i j=x)
    (j : J) (hb : ∀ x k, travelHeight x≤travelHeight (G.next x k j)) :
    TravelProperties G := by
  refine ⟨signed_step_travel G hs,?_,?_,?_⟩
  · intro rule x y C hxy
    apply G.no_min_visit rule x y C {x} rfl (by simpa using hxy.symm) i
    rintro z (rfl : z=x) b
    exact hh _ _
  · intro rule x y C hxy hv
    apply G.reflect.no_min_visit rule.reflect x y C {z | travelHeight x≤travelHeight z}
      (show travelHeight x ≤ travelHeight x from le_rfl) (not_le.mpr hxy) j _ (Game.ForcesMaxVisit.reflect G rule x y C hv)
    exact fun z hz k => le_trans (show travelHeight x ≤ travelHeight z from hz) (hb z k)
  · intro u v hlin he
    obtain ⟨s,t,h⟩ := he 0 i j
    rw [hh,zero_add] at h
    exact separated_moves_ne_zero u v hlin s t h.symm

theorem plane_column_safe (n : ℕ) (ω : BondField (Site (n+2))) (x : Site (n+2)) (k : Row) :
    travelHeight x≤travelHeight ((game (planeJump n) ω).next x k (true,true,true)) := by
  change travelHeight x≤travelHeight (x+displacement (planeJump n) k (true,true,true))
  cases k with
  | hold => simp [displacement]
  | descend b => cases b <;> simp [displacement,Column.reply]
  | search =>
    have hn : secondCoordinate n≠firstCoordinate n := fun h => by
      have hh := congrArg Fin.val h
      simp [firstCoordinate,secondCoordinate] at hh
    simp [displacement,travelHeight,planeJump,coordinateStep,hn]

theorem planar_travel (ω : BondField (Site 2)) : TravelProperties (n:=0) (planarGame ω) := by
  refine travel_of_barriers _ (planarGame_all_signed_steps ω) .hold ?_
    (true,true,true) (plane_column_safe 0 ω)
  intro x _
  exact add_zero x

theorem extended_travel (n : ℕ) (ω : BondField (Site (n+2))) :
    TravelProperties (extendedGame n ω) := by
  refine travel_of_barriers _ (extendedGame_all_signed_steps n ω) (some .hold) ?_
    (.inl (true,true,true)) ?_
  · intro x j
    cases j <;> exact add_zero x
  · intro x k
    cases k with
    | none => exact le_rfl
    | some i => exact plane_column_safe n ω x i

end
end FiniteRange.Games.Counterexample
