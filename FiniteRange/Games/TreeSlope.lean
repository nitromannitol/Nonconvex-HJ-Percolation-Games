import FiniteRange.Games.ObservedTreeLimit

/-! O4: bounded reward perturbations of an actual observed-tree value
are uniformly controlled each turn. The positive-progress tree has a
single deterministic Lipschitz limit on all affine tilts. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace TurnTree

variable {A X : Type*} [AddCommGroup X]

theorem total_reward_difference (tree : TurnTree A) (q : A→X) (g g' : X→A→ℝ) {C : ℝ}
    (hC : 0≤C) (h : ∀ x a, |g x a-g' x a|≤C) (n : ℕ) (x : X) :
    |tree.total q g n x-tree.total q g' n x|≤C*n := by
  induction n generalizing x with
  | zero => simp [total]
  | succ n ih =>
    let F := fun a => g x a+tree.total q g n (x+q a)
    let G := fun a => g' x a+tree.total q g' n (x+q a)
    have hδ (a : A) : |F a-G a|≤C*(n+1:ℕ) := by
      dsimp [F,G]
      rw [show g x a+tree.total q g n (x+q a)-(g' x a+tree.total q g' n (x+q a))=
        (g x a-g' x a)+(tree.total q g n (x+q a)-tree.total q g' n (x+q a)) by ring]
      exact (abs_add_le _ _).trans (by push_cast; linarith only [h x a,ih (x+q a)])
    have h₁ := tree.value_difference_le_cooperate F G (fun _ => C*(n+1:ℕ)) (fun a => (abs_le.mp (hδ a)).2)
    have h₂ := tree.value_difference_le_cooperate G F (fun _ => C*(n+1:ℕ)) (fun a => by linarith [(abs_le.mp (hδ a)).1])
    rw [cooperate_const] at h₁ h₂
    change |tree.value F-tree.value G|≤_
    exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

variable {d : ℕ}

theorem tiltedTotal_average_lip (tree : TurnTree A) (q : A→Site d)
    (f : PayoffField (Site d) A Unit) {D : ℝ} (hD : ∀ l, ‖embed (q l)‖≤D) (hD₀ : 0≤D)
    (p r : Space d) {n : ℕ} (hn : 0<n) (x : Site d) :
    |tree.tiltedTotal q p f n x/n-tree.tiltedTotal q r f n x/n|≤D*dist p r := by
  have h (x : Site d) (l : A) : |(f x l ()-linearPotential p (q l))-(f x l ()-linearPotential r (q l))|≤D*dist p r := by
    rw [show f x l ()-linearPotential p (q l)-(f x l ()-linearPotential r (q l))=
      -(linearPotential p (q l)-linearPotential r (q l)) by ring,abs_neg,linearPotential_sub,dist_eq_norm]
    exact (linearPotential_bound _ _).trans (by rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hD l) (norm_nonneg _))
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [← sub_div,abs_div,abs_of_pos hn',div_le_iff₀ hn']
  exact tree.total_reward_difference q _ _ (mul_nonneg hD₀ dist_nonneg) h n x

end TurnTree

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem observed_tree_limit_function (tree : TurnTree A) (q : A→Site d) (u : Space d) {a : ℝ}
    (ha : 0<a) (hgain : ∀ p : TurnTree.MaxTurnPlan tree, ∀ r : TurnTree.MinTurnPlan tree,
      a≤tree.planValue (fun l => linearPotential u (q l)) p r)
    (g : Ω→PayoffField (Site d) A Unit) {M D : ℝ} (hs : StandingHypotheses μ g M)
    (hD : ∀ l, ‖embed (q l)‖≤D) (hD₀ : 0≤D) :
    ∃ v : Space d→ℝ, (∀ p r, |v p-v r|≤D*dist p r) ∧
      ∀ p ε, 0<ε → ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |tree.tiltedTotal q p (g ω) n x/n-v p|}≤2*Real.exp (-c*n) := by
  choose v K hK hbias htail hae using fun p => observed_tree_horizon tree q u ha hgain g hs p
  have hconv (p : Space d) : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => tree.tiltedTotal q p (g ω) n 0/n) atTop (𝓝 (v p)) := by
    filter_upwards [hae p] with ω hω
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hω 0 (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    exact (hN n hn 0 (by simp [embed_zero])).trans_lt (half_lt_self hε)
  refine ⟨v,fun p r => ?_,fun p ε hε => htail p ε hε⟩
  obtain ⟨ω,hp,hr⟩ := ((hconv p).and (hconv r)).exists
  have h := (hp.sub hr).abs
  apply le_of_tendsto h
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact tree.tiltedTotal_average_lip q (g ω) hD hD₀ p r hn 0

end
end FiniteRange.Games
