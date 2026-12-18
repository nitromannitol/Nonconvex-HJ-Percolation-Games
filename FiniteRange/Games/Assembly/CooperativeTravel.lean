import FiniteRange.Games.Dimension
import FiniteRange.Games.VisitReflection

/-! C6. Exact cooperative travel time and a contrasting invariant
region argument for unilateral visits in any announcement order. -/
namespace FiniteRange.Games
noncomputable section
variable {X I J : Type*} {d : ℕ}

inductive Game.Travel (G : Game X I J) : X → ℕ → X → Prop
  | stay (x) : Travel G x 0 x
  | step (x y : X) (n : ℕ) (i : I) (j : J) :
      Travel G (G.next x i j) n y → Travel G x (n+1) y

namespace Counterexample

def latticeLength (x y : Site d) := ∑ i, (y i-x i).natAbs

private theorem toward (x y : Site d) (i : Fin d) (hi : x i≠y i) :
    ∃ z, (z=x+coordinateStep i ∨ z=x-coordinateStep i) ∧
      latticeLength x y=latticeLength z y+1 := by
  let z := if x i<y i then x+coordinateStep i else x-coordinateStep i
  refine ⟨z,by dsimp [z]; split <;> simp,?_⟩
  have he (j : Fin d) (hj : j≠i) : z j=x j := by
    dsimp [z]
    split <;> simp [coordinateStep,hj]
  have hd : (y i-x i).natAbs=(y i-z i).natAbs+1 := by
    dsimp [z]
    split <;> simp [coordinateStep] <;> omega
  have hr : (∑ j∈Finset.univ.erase i, (y j-x j).natAbs) =
      ∑ j∈Finset.univ.erase i, (y j-z j).natAbs :=
    Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_erase.mp hj).1]
  unfold latticeLength
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j => (y j-z j).natAbs) (Finset.mem_univ i),hr,hd,add_assoc]

theorem signed_step_travel (G : Game (Site d) I J)
    (hs : ∀ i x, (∃ a b, G.next x a b=x+coordinateStep i) ∧
      (∃ a b, G.next x a b=x-coordinateStep i)) (x y : Site d) :
    G.Travel x (latticeLength x y) y := by
  induction hn : latticeLength x y using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases he : x=y
    · subst x
      simp [latticeLength] at hn
      rw [← hn]
      exact .stay y
    obtain ⟨i,hi⟩ : ∃ i, x i≠y i := Function.ne_iff.mp he
    obtain ⟨z,hz,hl⟩ := toward x y i hi
    obtain ⟨a,b,hab⟩ : ∃ a b, G.next x a b=z := by
      rcases hz with rfl|rfl
      · exact (hs i x).1
      · exact (hs i x).2
    rw [← hn,hl]
    refine .step _ _ _ a b ?_
    rw [hab]
    exact ih _ (by omega) z rfl

end Counterexample

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [DecidableEq X]

theorem Game.no_min_visit (G : Game X I J) (rule : Rule) (x y : X) (C : ℝ)
    (S : Set X) (hx : x∈S) (hy : y∉S) (a : I)
    (hs : ∀ z∈S, ∀ b, G.next z a b∈S) : ¬G.ForcesMinVisit rule x y C := by
  intro hf
  have hl (n : ℕ) : ∀ z∈S, (n:ℝ)≤G.hitCost rule y n z := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      rw [G.hitCost_succ rule (show z≠y from fun he => hy (he ▸ hz)) n,Nat.cast_succ,add_comm]
      exact add_le_add le_rfl ((le_finiteMin _ _ (fun b => ih _ (hs z hz b))).trans
        (row_le_matrixValue rule (fun i j => G.hitCost rule y n (G.next z i j)) a))
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge ((hl n x hx).trans (Game.ForcesMinVisit.visitBound G rule x y C hf n))

end
end FiniteRange.Games
