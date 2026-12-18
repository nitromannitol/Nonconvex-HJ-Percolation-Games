import FiniteRange.Games.TreeRealProgress
import FiniteRange.Games.TreeOrientedTail
import FiniteRange.Games.TreeMean
import FiniteRange.Games.FunctionalProportional

/-! O1/O3: full finite-horizon convergence for a fixed observed turn
with positive expected progress for every pure contingent plan pair.
Both players may choose different branches after each observed choice. -/

open MeasureTheory Filter

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

theorem observed_tree_horizon (tree : TurnTree A) (q : A → Site d) (w : Space d) {a : ℝ}
    (ha : 0<a) (hgain : ∀ p : TurnTree.MaxTurnPlan tree, ∀ r : TurnTree.MinTurnPlan tree,
      a≤tree.planValue (fun l => linearPotential w (q l)) p r)
    (g : Ω → PayoffField (Site d) A Unit) {M : ℝ} (hs : StandingHypotheses μ g M) (p : Space d) :
    ∃ v K : ℝ, 0≤K ∧
      (∀ n : ℕ, 0<n → ∀ x : Site d,
        |(∫ ω, tree.tiltedTotal q p (g ω) n x/n ∂μ)-v|≤K*Real.sqrt (Real.log (2*n)/n)) ∧
      (∀ ε>0, ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |tree.tiltedTotal q p (g ω) n x/n-v|}≤2*Real.exp (-c*n)) ∧
      (∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
        dist (embed x) 0≤D*n → |tree.tiltedTotal q p (g ω) n x/n-v|≤ε) := by
  obtain ⟨u,hu⟩ := tree_integral_progress tree q w ha hgain
  obtain ⟨c,hc,ht⟩ := tree_oriented_tail tree q u (by norm_num : 0<(1:ℝ)) hu g hs.measurable hs.finiteRange
    (show 0<M+1 by linarith [hs.bound_nonneg]) (hs.bounded.mono fun ω hω x l => (hω x l ()).trans (by linarith))
  let B := ∑ l : A, ‖embed (q l)‖
  obtain ⟨D,hD⟩ := exists_nat_gt B
  have hm (l : A) : ‖embed (q l)‖≤D := (Finset.single_le_sum (f := fun l => ‖embed (q l)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ l)).trans hD.le
  have hpay : ∀ᵐ ω ∂μ, ∀ x l, |g ω x l ()-linearPotential p (q l)|≤M+D*‖p‖ := by
    filter_upwards [hs.bounded] with ω hω x l
    apply (abs_sub _ _).trans
    have h := (linearPotential_bound p (q l)).trans (mul_le_mul_of_nonneg_left (hm l) (norm_nonneg p))
    linarith only [h,hω x l ()]
  obtain ⟨v,K,hK,hbias,hprob⟩ := tree_gaussian_mean_limit tree q p g hs.measurable hs.stationary D hm
    (add_nonneg hs.bound_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) hc hpay (ht p)
  refine ⟨v,K,hK,hbias,hprob,?_⟩
  apply uniform_functional_ae_from_exp (fun n x ω => tree.tiltedTotal q p (g ω) n x/n) v
  intro ε hε
  obtain ⟨c',hc',h'⟩ := hprob ε hε
  exact ⟨c',2,hc',by norm_num,h'⟩

end
end FiniteRange.Games
