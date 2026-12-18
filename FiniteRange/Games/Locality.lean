import FiniteRange.Games.Record

/-! H2 and H4: dependence on the local reward vectors and terminal data,
including comparison of two different environments. -/

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [PseudoMetricSpace X]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable (G H : Game X I J)

theorem iterate_local_congr (rule : Rule) (a b : ℝ) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (f g : X → ℝ) (n : ℕ) (x : X)
    (hpay : ∀ y, dist y x ≤ D*n → ∀ i j, G.reward y i j = H.reward y i j)
    (hterminal : ∀ y, dist y x ≤ D*n → f y = g y) :
    (G.bellman rule a b)^[n] f x = (H.bellman rule a b)^[n] g x := by
  induction n generalizing x with
  | zero => exact hterminal x (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',bellman,bellman]
    congr 1
    funext i j
    rw [hpay x (by simp; positivity) i j, ← hnext x i j]
    rw [ih (G.next x i j)]
    · intro y hy
      apply hpay
      push_cast
      linarith [dist_triangle y (G.next x i j) x, hD x i j]
    · intro y hy
      apply hterminal
      push_cast
      linarith [dist_triangle y (G.next x i j) x, hD x i j]

theorem S_iterate_local_congr (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (f g : X → ℝ) (n : ℕ) (x : X)
    (hpay : ∀ y, dist y x ≤ D*n → ∀ i j, G.reward y i j = H.reward y i j)
    (hterminal : ∀ y, dist y x ≤ D*n → f y = g y) :
    (G.S rule)^[n] f x = (H.S rule)^[n] g x := by
  rw [G.S_apply_iterate,H.S_apply_iterate]
  exact congrArg Neg.neg (G.iterate_local_congr H rule 1 1 hD₀ hD hnext
    (fun y => -f y) (fun y => -g y) n x hpay (fun y hy => congrArg Neg.neg (hterminal y hy)))

/-- A contact at y only uses site entries and heights on its radius-R
ball. The strict cutoff is retained exactly in the equivalence. -/
theorem contact_local_congr (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (p q : X → ℝ) (v c R : ℝ) (hR : 0 ≤ R) (y : X) (W W' : X → ℝ)
    (hpay : ∀ x, dist x y ≤ R → ∀ i j, G.reward x i j = H.reward x i j)
    (hW : ∀ x, dist x y ≤ R → W x = W' x) :
    G.IsContact rule D p q v c R y W ↔ H.IsContact rule D p q v c R y W' := by
  have htransfer (x : X) (h : ℕ) (hfit : dist x y+D*h ≤ R) :
      (G.S rule)^[h] (fun z => p z+W z) x =
        (H.S rule)^[h] (fun z => p z+W' z) x := by
    apply G.S_iterate_local_congr H rule hD₀ hD hnext
    · intro z hz
      exact hpay z (by linarith [dist_triangle z x y])
    · intro z hz
      rw [hW z (by linarith [dist_triangle z x y])]
  constructor
  · intro hc
    refine ⟨?_,?_,?_⟩
    · rw [← hW y (by simpa using hR)]
      exact hc.1
    · intro z hz
      rw [← hW z hz]
      exact hc.2.1 z hz
    · intro x h hh hfit hx
      have hz : dist x y ≤ R := by
        have hnn : 0 ≤ D*(h:ℝ) := by positivity
        linarith
      rw [← hW x hz] at hx
      rw [← htransfer x h hfit,← hW x hz]
      exact hc.2.2 x h hh hfit hx
  · intro hc
    refine ⟨?_,?_,?_⟩
    · rw [hW y (by simpa using hR)]
      exact hc.1
    · intro z hz
      rw [hW z hz]
      exact hc.2.1 z hz
    · intro x h hh hfit hx
      have hz : dist x y ≤ R := by
        have hnn : 0 ≤ D*(h:ℝ) := by positivity
        linarith
      rw [hW x hz] at hx
      rw [htransfer x h hfit,hW x hz]
      exact hc.2.2 x h hh hfit hx

/-- Existence of a contact somewhere in the radius-R ball about a center. -/
def contactEvent (rule : Rule) (D : ℝ) (p q : X → ℝ) (v c R : ℝ) (center : X) : Prop :=
  ∃ y, dist y center ≤ R ∧ ∃ W : X → ℝ, G.IsContact rule D p q v c R y W

theorem contactEvent_local (rule : Rule) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hnext : ∀ x i j, G.next x i j = H.next x i j)
    (p q : X → ℝ) (v c R : ℝ) (hR : 0 ≤ R) (center : X)
    (hpay : ∀ x, dist x center ≤ 2*R → ∀ i j, G.reward x i j = H.reward x i j) :
    G.contactEvent rule D p q v c R center ↔ H.contactEvent rule D p q v c R center := by
  have hcontact (y : X) (hy : dist y center ≤ R) (W : X → ℝ) :=
    G.contact_local_congr H rule hD₀ hD hnext p q v c R hR y W W
      (fun x hx => hpay x (by linarith [dist_triangle x y center])) (fun _ _ => rfl)
  constructor
  · rintro ⟨y,hy,W,hW⟩
    exact ⟨y,hy,W,(hcontact y hy W).mp hW⟩
  · rintro ⟨y,hy,W,hW⟩
    exact ⟨y,hy,W,(hcontact y hy W).mpr hW⟩

end Game
end
end FiniteRange.Games
