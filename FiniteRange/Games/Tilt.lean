import FiniteRange.Games.RandomField
import FiniteRange.Games.Affine
import FiniteRange.Games.Blocks

/-! S1, H2: the tilted rewards on the actual Euclidean lattice, the pure
symbol, and the common Lipschitz comparison in tilt. -/

open scoped RealInnerProductSpace

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {Ω : Type*}

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem move_length (moves : I → J → Site d) (x : Site d) (i : I) (j : J) :
    dist (embed (x+moves i j)) (embed x) = ‖embed (moves i j)‖ := by
  rw [embed_add,dist_eq_norm,add_sub_cancel_left]

theorem linearPotential_bound (p : Space d) (x : Site d) :
    |linearPotential p x| ≤ ‖p‖*‖embed x‖ := by
  change |⟪p,embed x⟫| ≤ ‖p‖*‖embed x‖
  exact abs_real_inner_le_norm _ _

theorem linearPotential_sub (p q : Space d) (x : Site d) :
    linearPotential p x-linearPotential q x = linearPotential (p-q) x := by
  change ⟪p,embed x⟫ - ⟪q,embed x⟫ = ⟪p-q,embed x⟫
  rw [inner_sub_left]

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem sampleGame_bound (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p : Space d) {M D : ℝ}
    (hpay : ∀ x i j, |g ω x i j| ≤ M) (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D)
    (x : Site d) (i : I) (j : J) :
    |(sampleGame moves g ω p).reward x i j| ≤ M+D*‖p‖ := by
  change |g ω x i j-linearPotential p (moves i j)| ≤ _
  calc
    _ ≤ |g ω x i j|+|linearPotential p (moves i j)| := abs_sub _ _
    _ ≤ M+‖p‖*D := add_le_add (hpay x i j)
      ((linearPotential_bound p _).trans (mul_le_mul_of_nonneg_left (hD i j) (norm_nonneg _)))
    _ = _ := by ring

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] in
theorem sampleGame_tilt_perturbation (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p q : Space d) {D : ℝ} (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D)
    (x : Site d) (i : I) (j : J) :
    |(sampleGame moves g ω p).reward x i j-(sampleGame moves g ω q).reward x i j| ≤ D*‖p-q‖ := by
  change |g ω x i j-linearPotential p (moves i j) -
    (g ω x i j-linearPotential q (moves i j))| ≤ _
  rw [show g ω x i j-linearPotential p (moves i j) -
    (g ω x i j-linearPotential q (moves i j)) =
    -(linearPotential p (moves i j)-linearPotential q (moves i j)) by ring,
    abs_neg,linearPotential_sub,mul_comm]
  exact (linearPotential_bound _ _).trans (mul_le_mul_of_nonneg_left (hD i j) (norm_nonneg _))

/-- Common D-Lipschitz bound in the Euclidean norm for every horizon, site,
order, and sample, with no probabilistic assumptions. -/
theorem average_tilt_lipschitz (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p q : Space d) {D : ℝ} (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D)
    (rule : Rule) {n : ℕ} (hn : 0 < n) (x : Site d) :
    |(sampleGame moves g ω p).average rule n x-(sampleGame moves g ω q).average rule n x| ≤
      D*‖p-q‖ :=
  (sampleGame moves g ω p).average_perturbation (sampleGame moves g ω q) rule
    (fun _ _ _ => rfl) (sampleGame_tilt_perturbation moves g ω p q hD) hn x

theorem discount_tilt_lipschitz (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p q : Space d) {M D : ℝ} (hM : 0 ≤ M) (hD₀ : 0 ≤ D)
    (hpay : ∀ x i j, |g ω x i j| ≤ M) (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D)
    (rule : Rule) {rate : ℝ} (hr : 0 < rate) (hr' : rate ≤ 1) (x : Site d) :
    |(sampleGame moves g ω p).discountValue rule rate x-
      (sampleGame moves g ω q).discountValue rule rate x| ≤ D*‖p-q‖ :=
  (sampleGame moves g ω p).discountValue_perturbation (sampleGame moves g ω q) rule hr hr'
    (add_nonneg hM (mul_nonneg hD₀ (norm_nonneg p)))
    (add_nonneg hM (mul_nonneg hD₀ (norm_nonneg q)))
    (mul_nonneg hD₀ (norm_nonneg _))
    (sampleGame_bound moves g ω p hpay hD)
    (sampleGame_bound moves g ω q hpay hD) (fun _ _ _ => rfl)
    (sampleGame_tilt_perturbation moves g ω p q hD) x

/-- The one-turn value of the pure tilt with no random site payments. -/
def symbol (moves : I → J → Site d) (rule : Rule) (p : Space d) : ℝ :=
  matrixValue rule (fun i j => -linearPotential p (moves i j))

namespace Game

variable {X : Type*} (G : Game X I J)

theorem constantReward_evaluation (rule : Rule) (a b : ℝ) (ha : 0 ≤ a)
    (f : I → J → ℝ) (hf : ∀ x i j, G.reward x i j = f i j)
    (n : ℕ) (x : X) :
    G.evaluation rule a b n x = a*weightMass b n*matrixValue rule f := by
  induction n generalizing x with
  | zero => simp [weightMass]
  | succ n ih =>
    rw [evaluation_succ,bellman]
    simp only [hf,ih,matrixValue_affine rule a _ ha,weightMass]
    ring

end Game

theorem pureTilt_average (moves : I → J → Site d) (rule : Rule) (p : Space d)
    {n : ℕ} (hn : 0 < n) (x : Site d) :
    (latticeGame moves (fun _ i j => -linearPotential p (moves i j))).average rule n x =
      symbol moves rule p := by
  unfold Game.average Game.total
  rw [Game.constantReward_evaluation _ rule 1 1 zero_le_one _ (fun _ _ _ => rfl),
    weightMass_one,one_mul,← symbol]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- The bounded random payment perturbs the pure symbol by at most M. -/
theorem average_symbol_bound (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (ω : Ω) (p : Space d) {M : ℝ} (hpay : ∀ x i j, |g ω x i j| ≤ M)
    (rule : Rule) {n : ℕ} (hn : 0 < n) (x : Site d) :
    |(sampleGame moves g ω p).average rule n x-symbol moves rule p| ≤ M := by
  let H := latticeGame moves (fun _ i j => -linearPotential p (moves i j))
  rw [← pureTilt_average moves rule p hn x]
  apply (sampleGame moves g ω p).average_perturbation H rule (fun _ _ _ => rfl) _ hn x
  intro x i j
  change |g ω x i j-linearPotential p (moves i j) - -linearPotential p (moves i j)| ≤ M
  rw [show g ω x i j-linearPotential p (moves i j) - -linearPotential p (moves i j) = g ω x i j by ring]
  exact hpay x i j

theorem symbol_homogeneous (moves : I → J → Site d) (rule : Rule) (p : Space d) {a : ℝ}
    (ha : 0 ≤ a) : symbol moves rule (a • p) = a*symbol moves rule p := by
  unfold symbol
  have h : (fun i j => -linearPotential (a • p) (moves i j)) =
      (fun i j => a*(-linearPotential p (moves i j))+0) := by
    funext i j
    change -⟪a • p,embed (moves i j)⟫ = a*(-⟪p,embed (moves i j)⟫)+0
    rw [real_inner_smul_left]
    ring
  rw [h,matrixValue_affine rule a 0 ha,add_zero]

end
end FiniteRange.Games
