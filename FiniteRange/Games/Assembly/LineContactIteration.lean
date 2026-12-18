import FiniteRange.Games.Assembly.LinePlan

/-! L8–L9: iterating one-turn contacts over an annular dependence ball.
For the fixed-order one-sided case only the controlled successors need
the height cutoff, since each controlled step raises height by at most B. -/
namespace FiniteRange.Games
noncomputable section
namespace Game
variable {X I J : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- When every site in the reachable ball has the one-turn drift bound,
ordinary local Bellman comparison iterates it. -/
theorem contact_iterate_ball (G : Game X I J) (rule : Rule) {D c : ℝ}
    (hD : 0≤D) (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (W : X → ℝ) (n : ℕ) (x : X)
    (hcontact : ∀ y, dist y x≤D*n → G.S rule W y≤W y-c) :
    (G.S rule)^[n] W x≤W x-c*n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hlocal : ∀ y, dist y x≤D → (G.S rule)^[n] W y≤W y-c*n := by
      intro y hy
      apply ih y
      intro z hz
      apply hcontact z
      have hh := dist_triangle z y x
      push_cast
      linarith
    have hcmp := G.S_iterate_local_le rule hmove
      (f := (G.S rule)^[n] W) (g := fun y => W y+(-c*n)) 1 x
      (fun y hy => by simp only [Nat.cast_one,mul_one] at hy; linarith [hlocal y hy])
    rw [G.S_iterate_add_const,← Function.iterate_add_apply,Function.iterate_one] at hcmp
    rw [show 1+n=n+1 by omega] at hcmp
    have h0 := hcontact x (by simp; positivity)
    push_cast
    linarith

/-- Under a fixed order, Max's stationary plan preserves the contact
height cutoff over n turns if the initial height plus Bn is below R.
Only the contact in the local ball is needed. -/
theorem contact_iterate_plan (G : Game X I J) (rule : Rule) (hfixed : rule ≠ .fair)
    {D c R B M : ℝ} (hD : 0≤D) (_hM : 0≤M) (hB : 0≤B) (hBM : M+|c|≤B)
    (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hpay : ∀ x i j, |G.reward x i j|≤M)
    (W : X → ℝ) (n : ℕ) (x : X) (hheight : W x+B*n<R)
    (hcontact : ∀ y, dist y x≤D*n → W y<R → G.S rule W y≤W y-c) :
    (G.S rule)^[n] W x≤W x-c*n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hWx : W x<R := by nlinarith [mul_nonneg hB (show 0≤((n+1:ℕ):ℝ) by positivity)]
    have hcx := hcontact x (by simp; positivity) hWx
    have hsteps (j : J) := G.plan_height_step rule hfixed W x j hcx
    have hWstep (j : J) : W (G.planNext rule W x j)≤W x+B := by
      have hh := hsteps j
      linarith [(abs_le.mp (hpay x (G.planAction rule W x j) j)).2,neg_le_abs c]
    have hlocal (j : J) : (G.S rule)^[n] W (G.planNext rule W x j)≤W (G.planNext rule W x j)-c*n := by
      let y := G.planNext rule W x j
      apply ih y
      · have hh := hWstep j
        push_cast at hheight
        linarith
      intro z hz hWz
      apply hcontact z _ hWz
      have hy : dist y x≤D := hmove x _ j
      have ht := dist_triangle z y x
      push_cast
      linarith
    have hh := G.plan_upper rule hfixed W ((G.S rule)^[n] W) x (W x-c*((n+1:ℕ):ℝ)) (by
      intro j
      have h₁ := hsteps j
      have h₂ := hlocal j
      push_cast
      linarith)
    rw [Function.iterate_succ_apply']
    exact hh

end Game
end
end FiniteRange.Games
