import FiniteRange.Games.LineProfiles

/-! L4 and L6: the ordinary discounted value gives a true resolvent for
the undiscounted Bellman operator; recentered high and low resolvents have
the fixed gain used by the two-profile contradiction. A local residual
estimate passes to a proportional horizon via finite propagation. -/
open Filter Topology
namespace FiniteRange.Games
noncomputable section

namespace Game
variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- The paper's unnormalized w_δ, with λ=δ/(1+δ). -/
def resolvent (G : Game X I J) (rule : Rule) (δ : ℝ) (x : X) : ℝ :=
  G.discountValue rule (δ/(1+δ)) x/δ

theorem resolvent_eq (G : Game X I J) (rule : Rule) {δ M : ℝ} (hδ : 0 < δ)
    (hM : 0 ≤ M) (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X) :
    G.T rule (G.resolvent rule δ) x = (1+δ)*G.resolvent rule δ x := by
  let rate := δ/(1+δ)
  have hrate : 0 < rate := by dsimp [rate]; positivity
  have hrate' : rate ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1+δ)).mpr (by linarith)
  have hfix := congrFun (G.discountValue_fixedPoint rule hrate hrate' hM hpay) x
  unfold bellman at hfix
  have he : (fun i j => rate*G.reward x i j+(1-rate)*G.discountValue rule rate (G.next x i j)) =
      fun i j => rate*(G.reward x i j+G.resolvent rule δ (G.next x i j))+0 := by
    funext i j
    dsimp [rate,resolvent]
    field_simp
    ring
  rw [he,matrixValue_affine rule rate 0 hrate.le (fun i j => G.reward x i j+G.resolvent rule δ (G.next x i j)),add_zero] at hfix
  have hfix₁ : rate*G.T rule (G.resolvent rule δ) x = G.discountValue rule rate x := by
    simpa only [Game.T,Game.bellman,one_mul] using hfix
  have hfix' := (eq_div_iff hrate.ne').mpr (by linarith : G.T rule (G.resolvent rule δ) x*rate = G.discountValue rule rate x)
  rw [hfix']
  dsimp [rate,resolvent]
  field_simp

/-- A shifted high resolvent and shifted low resolvent have the fixed
Bellman gain wherever the former is positive and the latter negative. -/
theorem resolvent_profile_gain (G : Game X I J) (rule : Rule) {δ θ M c d : ℝ}
    (hδ : 0 < δ) (hθ : 0 < θ) (hM : 0 ≤ M)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) (x : X)
    (hp : 0 < G.resolvent rule δ x-c/δ) (hq : G.resolvent rule θ x-d/θ < 0) :
    ∃ i j, (G.resolvent rule δ x-c/δ)-(G.resolvent rule θ x-d/θ)+(c-d) ≤
      (G.resolvent rule δ (G.next x i j)-c/δ)-(G.resolvent rule θ (G.next x i j)-d/θ) := by
  let P := fun y => G.resolvent rule δ y-c/δ
  let Q := fun y => G.resolvent rule θ y-d/θ
  have hP : G.T rule P x = G.resolvent rule δ x*(1+δ)-c/δ := by
    dsimp [P]
    rw [show (fun y => G.resolvent rule δ y-c/δ) = fun y => G.resolvent rule δ y+(-c/δ) by
      funext y; ring,Game.T,Game.bellman_add_const,one_mul]
    change G.T rule (G.resolvent rule δ) x + (-c/δ) = _
    rw [G.resolvent_eq rule hδ hM hpay]
    ring
  have hQ : G.T rule Q x = G.resolvent rule θ x*(1+θ)-d/θ := by
    dsimp [Q]
    rw [show (fun y => G.resolvent rule θ y-d/θ) = fun y => G.resolvent rule θ y+(-d/θ) by
      funext y; ring,Game.T,Game.bellman_add_const,one_mul]
    change G.T rule (G.resolvent rule θ) x + (-d/θ) = _
    rw [G.resolvent_eq rule hθ hM hpay]
    ring
  obtain ⟨i,j,hstep⟩ := G.T_difference_successor rule P Q x
  rw [hP,hQ] at hstep
  have hp' : c < δ*G.resolvent rule δ x := by
    have h := (div_lt_iff₀ hδ).mp (show c/δ < G.resolvent rule δ x by linarith)
    linarith
  have hq' : θ*G.resolvent rule θ x < d := by
    have h := (lt_div_iff₀ hθ).mp (show G.resolvent rule θ x < d/θ by linarith)
    linarith
  refine ⟨i,j,?_⟩
  dsimp [P,Q] at hstep
  nlinarith

variable [PseudoMetricSpace X]

/-- Iterate a locally approximate additive eigenfunction. At every turn
only the remaining reachable ball needs the residual estimate. -/
theorem iterate_residual (G : Game X I J) (rule : Rule) {D e h : ℝ}
    (hD : 0 ≤ D) (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (f : X → ℝ) (n : ℕ) (x : X)
    (hres : ∀ y, dist y x ≤ D*n → |G.T rule f y-f y-h| ≤ e) :
    |(G.T rule)^[n] f x-f x-h*n| ≤ e*n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hsucc (i : I) (j : J) := ih (G.next x i j) (fun y hy => hres y (by
      have htri := dist_triangle y (G.next x i j) x
      push_cast
      linarith [hmove x i j]))
    have heq : (G.T rule)^[n+1] f x = G.T rule ((G.T rule)^[n] f) x := by
      rw [Function.iterate_succ_apply']
    have he' : G.T rule (fun y => f y+h*n) x = G.T rule f x+h*n := by
      unfold T
      rw [Game.bellman_add_const,one_mul]
    have hΔ : |G.T rule ((G.T rule)^[n] f) x-G.T rule (fun y => f y+h*n) x| ≤ e*n := by
      apply matrixValue_abs_sub_le
      intro i j
      simp only [one_mul]
      have hh := hsucc i j
      convert hh using 2; ring
    rw [he'] at hΔ
    have hx := hres x (by simp; positivity)
    rw [heq,Nat.cast_succ]
    have he'' : G.T rule ((G.T rule)^[n] f) x-f x-h*((n:ℝ)+1) =
        (G.T rule ((G.T rule)^[n] f) x-(G.T rule f x+h*n))+(G.T rule f x-f x-h) := by ring
    rw [he'']
    exact (abs_add_le _ _).trans (by linarith)

/-- If a centered corrector is uniformly small on the reachable ball,
its iterated residual bounds the value from zero terminal data. -/
theorem horizon_residual_bound (G : Game X I J) (rule : Rule) {D e h A : ℝ}
    (hD : 0 ≤ D) (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (f : X → ℝ) (n : ℕ) (x : X)
    (hf : ∀ y, dist y x ≤ D*n → |f y| ≤ A)
    (hres : ∀ y, dist y x ≤ D*n → |G.T rule f y-f y-h| ≤ e) :
    |G.total rule n x-h*n| ≤ 2*A+e*n := by
  have hh := G.iterate_residual rule hD hmove f n x hres
  have h₁ := G.iterate_local_le rule 1 1 zero_le_one hmove
    (f := fun _ => (0:ℝ)) (g := fun y => f y+A) n x (fun y hy => by linarith [(abs_le.mp (hf y hy)).1])
  have h₂ := G.iterate_local_le rule 1 1 zero_le_one hmove
    (f := fun y => f y+(-A)) (g := fun _ => (0:ℝ)) n x (fun y hy => by linarith [(abs_le.mp (hf y hy)).2])
  rw [G.iterate_add_const,one_pow,one_mul] at h₁ h₂
  change (G.T rule)^[n] (fun _ => 0) x ≤ (G.T rule)^[n] f x+A at h₁
  change (G.T rule)^[n] f x +(-A) ≤ (G.T rule)^[n] (fun _ => 0) x at h₂
  have heval : (G.T rule)^[n] (fun _ => 0) x = G.total rule n x := by
    rw [Game.total,Game.evaluation_iterate]; rfl
  rw [heval] at h₁ h₂
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1,(abs_le.mp (hf x (by simp; positivity))).1],
    by linarith [(abs_le.mp hh).2,(abs_le.mp (hf x (by simp; positivity))).2]⟩

/-- At δ=1/n, uniform error e for the normalized discount on the enlarged
reachable interval gives horizon average error at most 3e. -/
theorem horizon_from_discount (G : Game X I J) (rule : Rule) {D M e h : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hmove : ∀ x i j, dist (G.next x i j) x ≤ D)
    (hpay : ∀ x i j, |G.reward x i j| ≤ M) {n : ℕ} (hn : 0 < n) (x : X)
    (hdisc : ∀ y, dist y x ≤ D*n → |G.discountValue rule ((1/(n:ℝ))/(1+1/(n:ℝ))) y-h| ≤ e) :
    |G.average rule n x-h| ≤ 3*e := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let δ := 1/(n:ℝ)
  let f := fun y => G.resolvent rule δ y-(n:ℝ)*h
  have he (y : X) : G.resolvent rule δ y = (n:ℝ)*G.discountValue rule (δ/(1+δ)) y := by
    dsimp [resolvent,δ]; field_simp
  have hf : ∀ y, dist y x ≤ D*n → |f y| ≤ e*n := by
    intro y hy
    dsimp [f]
    rw [he,← mul_sub,abs_mul,abs_of_pos hn']
    exact (mul_le_mul_of_nonneg_left (hdisc y hy) hn'.le).trans_eq (mul_comm _ _)
  have hres : ∀ y, dist y x ≤ D*n → |G.T rule f y-f y-h| ≤ e := by
    intro y hy
    have ht : G.T rule f y = G.T rule (G.resolvent rule δ) y-(n:ℝ)*h := by
      dsimp [f]
      rw [show (fun x => G.resolvent rule δ x-(n:ℝ)*h) = fun x => G.resolvent rule δ x+(-(n:ℝ)*h) by funext x; ring,
        Game.T,Game.bellman_add_const,one_mul]
      ring
    rw [ht,G.resolvent_eq rule (by dsimp [δ]; positivity) hM hpay]
    have hcalc : (1+δ)*G.resolvent rule δ y-(n:ℝ)*h-f y-h =
        G.discountValue rule (δ/(1+δ)) y-h := by
      dsimp [f]
      rw [he]
      dsimp [δ]
      field_simp
      ring
    rw [hcalc]
    exact hdisc y hy
  have hbound := G.horizon_residual_bound rule hD hmove f n x hf hres
  unfold average
  rw [show G.total rule n x/(n:ℝ)-h = (G.total rule n x-h*n)/(n:ℝ) by field_simp,abs_div,abs_of_pos hn']
  apply (div_le_iff₀ hn').mpr
  linarith

end Game
end
end FiniteRange.Games
