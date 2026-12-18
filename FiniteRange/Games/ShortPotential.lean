import FiniteRange.Games.ShortCalendar
import FiniteRange.Games.PolicyPotential

/-! L7: short-block centered continuation and quantitative boundary
errors on reachable starts. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G : Game X I J)

def shortPotential (rule : Rule) (h : ℝ) (t : ℕ) (x : X) : ℝ :=
  G.total rule (shortRemaining t) x-h*(shortRemaining t)

theorem shortPotential_bound (rule : Rule) {M h : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hpay : ∀ x i j, |G.reward x i j|≤M) (t : ℕ) (x : X) :
    |G.shortPotential rule h t x|≤2*M*shortBlockLength t := by
  unfold shortPotential
  have hb := G.total_bound rule hpay (shortRemaining t) x
  have hr : (shortRemaining t:ℝ)≤shortBlockLength t := by exact_mod_cast (shortRemaining_bounds t).2
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (shortRemaining t))]
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) (shortRemaining t)),mul_le_mul_of_nonneg_left hr hM]

def shortBoundaryError (M ε : ℝ) (T t : ℕ) : ℝ :=
  if shortRemaining t=1 then if T≤t+1 then ε*shortBlockLength (t+1) else 2*M*shortBlockLength (t+1) else 0

theorem shortPotential_step (rule : Rule) {M h D ε : ℝ} (hM : 0≤M) (hh : |h|≤M)
    (hD : ∀ x i j, dist (G.next x i j) x≤D) (hpay : ∀ x i j, |G.reward x i j|≤M)
    (origin : X) (T : ℕ)
    (hsmall : ∀ t≥T, ∀ x, dist x origin≤D*t →
      |G.total rule (shortBlockLength t) x-h*(shortBlockLength t)|≤ε*shortBlockLength t)
    (t : ℕ) (x : X) (hx : dist x origin≤D*t) :
    h+G.shortPotential rule h t x-shortBoundaryError M ε T t≤G.T rule (G.shortPotential rule h (t+1)) x ∧
      G.T rule (G.shortPotential rule h (t+1)) x≤h+G.shortPotential rule h t x+shortBoundaryError M ε T t := by
  by_cases hboundary : shortRemaining t=1
  · have hnext (i : I) (j : J) : dist (G.next x i j) origin≤D*((t+1:ℕ):ℝ) := by
      push_cast
      linarith [dist_triangle (G.next x i j) x origin,hD x i j]
    have herror (i : I) (j : J) : |G.shortPotential rule h (t+1) (G.next x i j)|≤shortBoundaryError M ε T t := by
      unfold shortBoundaryError
      rw [if_pos hboundary]
      split
      · rename_i ht
        have h := hsmall (t+1) ht (G.next x i j) (hnext i j)
        simpa [shortPotential,shortRemaining,hboundary] using h
      · exact G.shortPotential_bound rule hM hh hpay (t+1) (G.next x i j)
    have hT : |G.T rule (G.shortPotential rule h (t+1)) x-G.total rule 1 x|≤shortBoundaryError M ε T t := by
      unfold Game.T Game.bellman Game.total
      simp only [Game.evaluation_succ,Game.evaluation_zero,one_mul,mul_zero,add_zero]
      apply matrixValue_abs_sub_le
      intro i j
      simpa only [one_mul,Game.evaluation_zero,add_zero,add_sub_cancel_left] using herror i j
    unfold shortPotential at *
    rw [hboundary,Nat.cast_one,mul_one]
    exact ⟨by linarith [(abs_le.mp hT).1],by linarith [(abs_le.mp hT).2]⟩
  · have hr := (shortRemaining_bounds t).1
    have hr' : (shortRemaining t:ℝ)=(shortRemaining t-1:ℕ)+1 := by
      exact_mod_cast (show shortRemaining t=(shortRemaining t-1)+1 by omega)
    have he : G.shortPotential rule h (t+1)=fun y => G.total rule (shortRemaining t-1) y+(-h*(shortRemaining t-1:ℕ)) := by
      funext y
      unfold shortPotential
      rw [show shortRemaining (t+1)=shortRemaining t-1 by simp [shortRemaining,hboundary]]
      ring
    have hstep : G.T rule (G.shortPotential rule h (t+1)) x=h+G.shortPotential rule h t x := by
      rw [he]
      have hh := G.bellman_add_const rule 1 1 (-h*(shortRemaining t-1:ℕ)) (G.total rule (shortRemaining t-1)) x
      simp only [one_mul] at hh
      change G.T rule (fun y => G.total rule (shortRemaining t-1) y+(-h*(shortRemaining t-1:ℕ))) x=
        G.T rule (G.total rule (shortRemaining t-1)) x+(-h*(shortRemaining t-1:ℕ)) at hh
      rw [hh]
      have htotal : G.T rule (G.total rule (shortRemaining t-1)) x=G.total rule (shortRemaining t) x := by
        nth_rw 2 [show shortRemaining t=(shortRemaining t-1)+1 by omega]
        rfl
      rw [htotal]
      unfold shortPotential
      rw [hr']
      ring
    rw [hstep]
    simp [shortBoundaryError,hboundary]

end Game
end
end FiniteRange.Games
