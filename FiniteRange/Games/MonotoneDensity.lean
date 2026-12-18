import FiniteRange.Games.BernoulliBenchmark
import FiniteRange.Games.DensitySqueeze
import FiniteRange.Games.Tilt

/-! G3: monotonicity of the actual two evaluations under the common
uniform-label coupling. Thus the common-density event applies to both
evaluations, with no restriction to a single announcement rule. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

namespace Game

variable {X I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem evaluation_reward_mono (G H : Game X I J) (rule : Rule) {a b : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hnext : ∀ x i j, G.next x i j=H.next x i j)
    (hpay : ∀ x i j, G.reward x i j≤H.reward x i j) (n : ℕ) (x : X) :
    G.evaluation rule a b n x≤H.evaluation rule a b n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [evaluation_succ,bellman]
    apply matrixValue_mono
    intro i j
    rw [← hnext]
    exact add_le_add (mul_le_mul_of_nonneg_left (hpay x i j) ha)
      (mul_le_mul_of_nonneg_left (ih (G.next x i j)) hb)

theorem average_reward_mono (G H : Game X I J) (rule : Rule)
    (hnext : ∀ x i j, G.next x i j=H.next x i j)
    (hpay : ∀ x i j, G.reward x i j≤H.reward x i j) (n : ℕ) (x : X) :
    G.average rule n x≤H.average rule n x :=
  div_le_div_of_nonneg_right (G.evaluation_reward_mono H rule zero_le_one zero_le_one hnext hpay n x) (Nat.cast_nonneg _)

theorem discount_reward_mono (G H : Game X I J) (rule : Rule) {rate : ℝ}
    (hr : 0<rate) (hr' : rate≤1) {M : ℝ} (hM : 0≤M)
    (hG : ∀ x i j, |G.reward x i j|≤M) (hH : ∀ x i j, |H.reward x i j|≤M)
    (hnext : ∀ x i j, G.next x i j=H.next x i j)
    (hpay : ∀ x i j, G.reward x i j≤H.reward x i j) (x : X) :
    G.discountValue rule rate x≤H.discountValue rule rate x :=
  le_of_tendsto_of_tendsto' (G.discount_tendsto rule hr hr' hM hG x)
    (H.discount_tendsto rule hr hr' hM hH x) (fun n =>
      G.evaluation_reward_mono H rule hr.le (sub_nonneg.mpr hr') hnext hpay n x)

end Game

theorem density_horizon_mono (ω : Site 2 → ℝ) (p : Space 2) (rule : Rule) (n : ℕ) (x : Site 2) :
    Monotone (fun θ => (sampleGame benchmarkMoves (densityField θ) ω p).average rule n x) := by
  intro θ θ' h
  apply Game.average_reward_mono (sampleGame benchmarkMoves (densityField θ) ω p)
    (sampleGame benchmarkMoves (densityField θ') ω p) rule (fun _ _ _ => rfl)
  intro y i j
  exact sub_le_sub_right (densityField_mono ω h y i j) _

theorem density_discount_mono (ω : Site 2 → ℝ) (p : Space 2) (rule : Rule)
    (rate : ℝ) (hr : 0<rate) (hr' : rate≤1) (x : Site 2) :
    Monotone (fun θ => (sampleGame benchmarkMoves (densityField θ) ω p).discountValue rule rate x) := by
  intro θ θ' h
  let M := 1+∑ a : Bool×Bool, |linearPotential p (benchmarkMoves a.1 a.2)|
  have hM : 0≤M := by dsimp [M]; positivity
  have hp (θ : ℝ) (y : Site 2) (i j : Bool) :
      |(sampleGame benchmarkMoves (densityField θ) ω p).reward y i j|≤M := by
    have h₁ : |densityField θ ω y i j|≤1 := by
      simp [densityField,densityPayment]; split <;> norm_num
    have h₂ : |linearPotential p (benchmarkMoves i j)|≤M-1 := by
      have h := Finset.single_le_sum (f := fun a : Bool×Bool => |linearPotential p (benchmarkMoves a.1 a.2)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ (i,j))
      dsimp [M]
      linarith
    change |densityField θ ω y i j-linearPotential p (benchmarkMoves i j)|≤M
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  apply Game.discount_reward_mono _ _ rule hr hr' hM (hp θ) (hp θ') (fun _ _ _ => rfl)
  intro y i j
  exact sub_le_sub_right (densityField_mono ω h y i j) _

/-- All densities on a common event for finite horizons at a chosen slope
and any specified nontrivial filter of horizon/start pairs. The G1
conclusion supplies hconv for each density. -/
theorem benchmark_horizon_density_event (p : Space 2) (rule : Rule)
    (l : Filter (ℕ×Site 2)) [NeBot l] (v : ℝ → ℝ)
    (hconv : ∀ θ, ∀ᵐ ω ∂uniformLabels (Site 2),
      Tendsto (fun nx => (sampleGame benchmarkMoves (densityField θ) ω p).average rule nx.1 nx.2) l (𝓝 (v θ))) :
    Monotone v ∧ ∀ᵐ ω ∂uniformLabels (Site 2), ∀ θ,
      Tendsto (fun nx => (sampleGame benchmarkMoves (densityField θ) ω p).average rule nx.1 nx.2) l (𝓝 (v θ)) :=
  density_common_event l _ v (fun ω nx => density_horizon_mono ω p rule nx.1 nx.2) hconv

/-- The analogous common event for discounts, with rates in (0,1]. -/
theorem benchmark_discount_density_event (p : Space 2) (rule : Rule)
    (l : Filter (↥(Set.Ioc (0:ℝ) 1) × Site 2)) [NeBot l] (v : ℝ → ℝ)
    (hconv : ∀ θ, ∀ᵐ ω ∂uniformLabels (Site 2),
      Tendsto (fun rx => (sampleGame benchmarkMoves (densityField θ) ω p).discountValue rule rx.1.val rx.2) l (𝓝 (v θ))) :
    Monotone v ∧ ∀ᵐ ω ∂uniformLabels (Site 2), ∀ θ,
      Tendsto (fun rx => (sampleGame benchmarkMoves (densityField θ) ω p).discountValue rule rx.1.val rx.2) l (𝓝 (v θ)) :=
  density_common_event l _ v (fun ω rx => density_discount_mono ω p rule rx.1.val rx.1.property.1 rx.1.property.2 rx.2) hconv

end
end FiniteRange.Games
