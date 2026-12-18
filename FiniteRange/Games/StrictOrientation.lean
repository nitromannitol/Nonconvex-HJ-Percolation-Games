import FiniteRange.Games.OrientedLimit
import FiniteRange.Games.Tilt

/-! O1: the strict integer orientation of G1(iii) gives the actual
finite-horizon convergence and its explicit bias and tail bounds at
every fixed tilt and rule. -/

open MeasureTheory Filter

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem strict_orientation_horizon (q : I → J → Site d) (u : Site d)
    (hstep : ∀ i j, 1≤ integerDot u (q i j)) (g : Ω → PayoffField (Site d) I J)
    {M : ℝ} (h : StandingHypotheses μ g M) (p : Space d) (rule : Rule) :
    ∃ v K : ℝ, 0≤K ∧
      (∀ n : ℕ, 0<n → ∀ x : Site d,
        |(∫ ω, (sampleGame q g ω p).average rule n x ∂μ)-v|≤K*Real.sqrt (Real.log (2*n)/n)) ∧
      (∀ ε>0, ∃ c C : ℝ, 0<c∧0<C∧∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-v|}≤C*Real.exp (-c*n)) ∧
      (∀ᵐ ω ∂μ, ∀ D : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
        dist (embed x) 0≤D*n → |(sampleGame q g ω p).average rule n x-v|≤ε) := by
  let D₀ := ∑ ij : I×J, ‖embed (q ij.1 ij.2)‖
  obtain ⟨D,hD⟩ := exists_nat_gt D₀
  have hmove (i : I) (j : J) : ‖embed (q i j)‖≤D := (Finset.single_le_sum
    (f := fun ij : I×J => ‖embed (q ij.1 ij.2)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i,j))).trans hD.le
  have hM : 0<M+1 := by linarith [h.bound_nonneg]
  obtain ⟨c,hc,htail⟩ := strictly_oriented_tail q u hstep g h.measurable h.finiteRange hM
    (h.bounded.mono fun ω hω x i j => (hω x i j).trans (by linarith))
  have hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j-linearPotential p (q i j)|≤M+D*‖p‖ :=
    h.bounded.mono fun ω hω x i j => sampleGame_bound q g ω p hω hmove x i j
  obtain ⟨v,K,hK,hbias,ht,ha⟩ := oriented_mean_limit q g h.measurable h.stationary p rule D hmove
    (show 0≤M+D*‖p‖ from add_nonneg h.bound_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))) hc hb (htail p rule)
  refine ⟨v,K,hK,hbias,?_,ha⟩
  intro ε hε
  obtain ⟨c',hc',h'⟩ := ht ε hε
  exact ⟨c',2,hc',by norm_num,h'⟩

end
end FiniteRange.Games
