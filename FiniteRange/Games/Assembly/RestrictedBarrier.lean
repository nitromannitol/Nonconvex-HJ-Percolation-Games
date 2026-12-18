import FiniteRange.Games.Assembly.LinePlan

/-! L8–L9: induction on age on a retained domain. The inner branch uses
only successors of the chosen stationary plan, including both orders
under the fair coin. The outer branch uses the entire reachable ball,
which stays on the tested side. -/
open Set
namespace FiniteRange.Games
noncomputable section
namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem plan_monotone (G : Game X I J) (rule : Rule) (hfixed : rule ≠ .fair)
    (W f : X → ℝ) (x : X) (h : ∀ j, f (G.planNext rule W x j)≤W (G.planNext rule W x j)) :
    G.S rule f x≤G.S rule W x := by
  apply G.plan_upper rule hfixed W f x
  intro j
  have hh := G.plan_height_step rule hfixed W x j (c := W x-G.S rule W x) (by linarith)
  linarith [h j]

/-- The stationary plan comparison also holds in the fair game when
both of its constituent plans stay in the retained domain. -/
theorem fair_plan_monotone (G : Game X I J) (W f : X → ℝ) (x : X)
    (h₁ : ∀ j, f (G.planNext .maxFirst W x j)≤W (G.planNext .maxFirst W x j))
    (h₂ : ∀ j, f (G.planNext .minFirst W x j)≤W (G.planNext .minFirst W x j)) :
    G.S .fair f x≤G.S .fair W x := by
  have h₁' := G.plan_monotone .maxFirst (by decide) W f x h₁
  have h₂' := G.plan_monotone .minFirst (by decide) W f x h₂
  unfold S T bellman at *
  simp only [matrixValue] at *
  linarith

def ControlledSuccessor (G : Game X I J) (rule : Rule) (W : X → ℝ) (x y : X) : Prop :=
  if rule=.fair then ∃ j, y=G.planNext .maxFirst W x j ∨ y=G.planNext .minFirst W x j
  else ∃ j, y=G.planNext rule W x j

variable [PseudoMetricSpace X]

/-- Induct over every integer age. In the inner branch the relevant
successor inequalities are restricted to controlled sites. On the outer
branch one finite-propagation step of length age(x) works inside the
retained domain, while shorter ages are covered by the direct bound. -/
theorem restricted_barrier_induction (G : Game X I J) (rule : Rule)
    (L : Set X) (ell W g F : X → ℝ) (first : X → Prop) (age : X → ℕ)
    {D k : ℝ} (hmove : ∀ x i j, dist (G.next x i j) x≤D)
    (hinit : ∀ x∈L, ell x≤F x)
    (hfirst : ∀ x∈L, first x → F x=W x ∧ G.S rule W x+k≤W x ∧
      ∀ y, G.ControlledSuccessor rule W x y → y∈L ∧ F y≤W y)
    (houter : ∀ x∈L, ¬ first x → F x=g x ∧ 0<age x ∧
      ((G.S rule)^[age x] g x+k*(age x:ℝ)≤g x) ∧
      ∀ y, dist y x≤D*(age x:ℝ) → y∈L ∧ F y≤g y)
    (hshort : ∀ x∈L, ¬ first x → ∀ n<age x, (G.S rule)^[n] ell x+k*n≤F x) :
    ∀ n : ℕ, ∀ x∈L, (G.S rule)^[n] ell x+k*n≤F x := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx
    by_cases hn : n=0
    · subst n
      simpa using hinit x hx
    by_cases hf : first x
    · obtain ⟨he,hc,hctrl⟩ := hfirst x hx hf
      let f := fun y => (G.S rule)^[n-1] ell y+k*((n-1:ℕ):ℝ)
      have hmono : G.S rule f x≤G.S rule W x := by
        by_cases hr : rule=.fair
        · subst rule
          apply G.fair_plan_monotone W f x
          · intro j
            have hh := hctrl (G.planNext .maxFirst W x j) (by simp only [ControlledSuccessor,if_true]; exact ⟨j,Or.inl rfl⟩)
            exact (ih (n-1) (by omega) _ hh.1).trans hh.2
          · intro j
            have hh := hctrl (G.planNext .minFirst W x j) (by simp only [ControlledSuccessor,if_true]; exact ⟨j,Or.inr rfl⟩)
            exact (ih (n-1) (by omega) _ hh.1).trans hh.2
        · apply G.plan_monotone rule hr W f x
          intro j
          have hh := hctrl (G.planNext rule W x j) (by simp only [ControlledSuccessor,if_neg hr]; exact ⟨j,rfl⟩)
          exact (ih (n-1) (by omega) _ hh.1).trans hh.2
      have h1 : G.S rule f x = (G.S rule)^[n] ell x+k*((n-1:ℕ):ℝ) := by
        have hh := G.S_iterate_add_const rule ((G.S rule)^[n-1] ell) (k*((n-1:ℕ):ℝ)) 1 x
        rw [← Function.iterate_add_apply,show 1+(n-1)=n by omega,Function.iterate_one] at hh
        exact hh
      rw [h1,Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hmono
      rw [he]
      nlinarith only [hmono,hc]
    · obtain ⟨he,ht,hc,hball⟩ := houter x hx hf
      let t := age x
      by_cases hn' : n<t
      · exact hshort x hx hf n hn'
      · have htn : t≤n := le_of_not_gt hn'
        have hlast : n-t<n := by omega
        have hcmp := G.S_iterate_local_le rule hmove
          (f := fun y => (G.S rule)^[n-t] ell y+k*((n-t:ℕ):ℝ)) (g := g) t x (fun y hy => by
            have hh := hball y hy
            exact (ih (n-t) hlast y hh.1).trans hh.2)
        rw [G.S_iterate_add_const,← Function.iterate_add_apply,show t+(n-t)=n by omega,Nat.cast_sub htn] at hcmp
        rw [he]
        nlinarith only [hcmp,hc]

omit [PseudoMetricSpace X] in
/-- The direct short-age estimate on a support branch. -/
theorem affine_short_age_bound (G : Game X I J) (rule : Rule) (ell : X → ℝ) (x : X)
    {M k δ τ l : ℝ} (hM : 0≤M) (hl : 0≤l) (_hτ : 0≤τ)
    (hpay : ∀ x i j, |(G.tilt ell).reward x i j|≤M)
    (hsmall : (M+|k|)*τ≤δ) {n : ℕ} (hn : (n:ℝ)≤τ*l) :
    (G.S rule)^[n] ell x+k*n≤ell x+δ*l := by
  rw [G.dual_iterate_affine]
  have hh := ((abs_le.mp ((G.tilt ell).total_bound rule hpay n x)).1)
  have h₁ := mul_le_mul_of_nonneg_left hn (show 0≤M+|k| by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hsmall hl
  have hk := mul_le_mul_of_nonneg_right (le_abs_self k) (show (0:ℝ)≤n by positivity)
  nlinarith

/-- In dimension one the support is exactly affine on each side. No
Taylor remainder is needed for the exterior comparison. -/
theorem affine_support_step (G : Game X I J) (rule : Rule)
    {D k : ℝ} (hmove : ∀ x i j, dist (G.next x i j) x≤D) (ell g : X → ℝ)
    (c : ℝ) (x : X) (t : ℕ) (hlocal : ∀ y, dist y x≤D*t → g y≤ell y+c)
    (hx : g x=ell x+c) (hlow : k*t≤(G.tilt ell).total rule t x) :
    (G.S rule)^[t] g x+k*t≤g x := by
  have hh := G.S_iterate_local_le rule hmove (f := g) (g := fun y => ell y+c) t x hlocal
  rw [G.S_iterate_add_const,G.dual_iterate_affine rule ell] at hh
  linarith

end Game
end
end FiniteRange.Games
