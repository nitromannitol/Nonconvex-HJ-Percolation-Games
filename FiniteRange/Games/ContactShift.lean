import FiniteRange.Games.Locality
import FiniteRange.Games.Affine

/-! H4: translation covariance of the actual contact event, including its
strict height cutoff. Affine constants cancel under translation, since
the dual evolution commutes with addition of constants. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [AddCommGroup X] [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

omit [PseudoMetricSpace X] in
theorem S_iterate_translate (moves : I → J → X) (g : X → I → J → ℝ)
    (rule : Rule) (z : X) (f : X → ℝ) (n : ℕ) (x : X) :
    ((latticeGame moves (fun x => g (x+z))).S rule)^[n] (fun x => f (x+z)) x =
      ((latticeGame moves g).S rule)^[n] f (x+z) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    unfold Game.S Game.T Game.bellman latticeGame
    congr 2
    funext i j
    simp only [one_mul]
    have hih := ih (x+moves i j)
    unfold Game.S Game.T Game.bellman latticeGame at hih
    simp only [one_mul] at hih
    rw [hih,show x+moves i j+z = x+z+moves i j by abel]

/-- Transport an actual contact by an integer lattice translation. -/
theorem IsContact_translate (moves : I → J → X) (g : X → I → J → ℝ)
    (hmetric : ∀ x y z : X, dist (x+z) (y+z) = dist x y)
    (rule : Rule) (D : ℝ) (p q : X →+ ℝ) (v c R : ℝ) (y z : X) (W : X → ℝ)
    (h : (latticeGame moves g).IsContact rule D p q v c R (y+z) W) :
    (latticeGame moves (fun x => g (x+z))).IsContact rule D p q v c R y (fun x => W (x+z)) := by
  let G := latticeGame moves g
  let H := latticeGame moves (fun x => g (x+z))
  refine ⟨h.1,?_,?_⟩
  · intro x hx
    have hh := h.2.1 (x+z) (by rwa [hmetric])
    simp only [map_add,hmetric] at hh
    linarith
  · intro x n hn hfit hW
    have hfit' : dist (x+z) (y+z)+D*n ≤ R := by rwa [hmetric]
    have hh := h.2.2 (x+z) n hn hfit' hW
    have hc := S_iterate_translate moves g rule z (fun x => p x+W x) n x
    rw [show (fun x => p (x+z)+W (x+z)) =
      (fun x => (p x+W (x+z))+p z) by funext x; rw [map_add]; ring] at hc
    rw [H.S_iterate_add_const] at hc
    rw [map_add] at hh
    change (H.S rule)^[n] (fun x => p x+W (x+z)) x ≤ p x+W (x+z)-c*n
    linarith

theorem contactEvent_translate (moves : I → J → X) (g : X → I → J → ℝ)
    (hmetric : ∀ x y z : X, dist (x+z) (y+z) = dist x y)
    (rule : Rule) (D : ℝ) (p q : X →+ ℝ) (v c R : ℝ) (x z : X) :
    (latticeGame moves (fun y => g (y+z))).contactEvent rule D p q v c R x ↔
      (latticeGame moves g).contactEvent rule D p q v c R (x+z) := by
  constructor
  · rintro ⟨y,hy,W,hW⟩
    have hh := IsContact_translate moves (fun x => g (x+z)) hmetric rule D p q v c R
      (y+z) (-z) W (by simpa only [add_neg_cancel_right] using hW)
    refine ⟨y+z,by rwa [hmetric],fun x => W (x+(-z)),?_⟩
    simpa only [neg_add_cancel_right] using hh
  · rintro ⟨y,hy,W,hW⟩
    have hh := IsContact_translate moves g hmetric rule D p q v c R (y-z) z W
      (by simpa only [sub_add_cancel] using hW)
    refine ⟨y-z,?_,fun x => W (x+z),hh⟩
    rw [← hmetric (y-z) x z,sub_add_cancel]
    exact hy

end
end FiniteRange.Games
