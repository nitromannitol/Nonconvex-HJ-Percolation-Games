import FiniteRange.Games.PairComparison

/-! S4/S5: conjugate the actual one-turn comparison by a linear tilt.
The tied entry receives the common jump's tilt and the exceptional
moves receive the respective signed directional tilts. -/

namespace FiniteRange.Games

noncomputable section

variable {X I J : Type*} [AddCommGroup X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem pair_tilt_envelopes (q : I → J → X) (g : X → I → J → ℝ)
    (rule : Rule) (e v : X) (A : X → ℝ) (M : ℝ)
    (h : (latticeGame q g).PairBounds rule e v A M) (p : X →+ ℝ) (x : X) (f : X → ℝ) :
    min (-M+p e+f (x-e)) (A x-p v+f (x+v)) ≤
      ((latticeGame q g).tilt p).T rule f x ∧
      ((latticeGame q g).tilt p).T rule f x ≤
        max (M-p e+f (x+e)) (A x-p v+f (x+v)) := by
  let G := latticeGame q g
  let F := fun x => f x-p x
  have hc := h x F
  have ht : G.T rule F x = (G.tilt p).T rule f x-p x := by
    have he : (fun i j => G.reward x i j+F (G.next x i j)) =
      (fun i j => (G.tilt p).reward x i j+f (G.next x i j)+(-p x)) := by
      funext i j
      simp only [Game.tilt,F]
      ring
    simp only [Game.T,Game.bellman,one_mul]
    rw [he,matrixValue_add_const]
    simp only [Game.tilt]
    ring
  change min (-M+F (x-e)) (A x+F (x+v)) ≤ G.T rule F x ∧
      G.T rule F x ≤ max (M+F (x+e)) (A x+F (x+v)) at hc
  rw [ht] at hc
  have h₁ : -M+F (x-e) = (-M+p e+f (x-e))-p x := by simp [F,map_sub]; ring
  have h₂ : A x+F (x+v) = (A x-p v+f (x+v))-p x := by simp [F,map_add]; ring
  have h₃ : M+F (x+e) = (M-p e+f (x+e))-p x := by simp [F,map_add]; ring
  rw [h₁,h₂,h₃,min_sub_sub_right,max_sub_sub_right] at hc
  exact ⟨by linarith [hc.1],by linarith [hc.2]⟩

/-- The same pair comparison at any tilt, with increased payment bound. -/
theorem pair_tilt_bounds (q : I → J → X) (g : X → I → J → ℝ)
    (rule : Rule) (e v : X) (A : X → ℝ) (M B : ℝ)
    (h : (latticeGame q g).PairBounds rule e v A M) (p : X →+ ℝ)
    (hB : M+|p e|≤B) : ((latticeGame q g).tilt p).PairBounds rule e v (fun x => A x-p v) B := by
  intro x f
  have hp := pair_tilt_envelopes q g rule e v A M h p x f
  constructor
  · apply le_trans (min_le_min _ le_rfl) hp.1
    linarith [neg_le_abs (p e)]
  · apply hp.2.trans (max_le_max _ le_rfl)
    linarith [neg_le_abs (p e)]

end
end FiniteRange.Games
