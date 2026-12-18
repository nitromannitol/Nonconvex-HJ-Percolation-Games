import FiniteRange.Games.ShortFieldEvent
import FiniteRange.Games.FairPolicyValues
import FiniteRange.Games.Tilt

/-! L7: actual fixed-site strong tails of the stationary lattice game
supply the field event for public-coin play, at every starting site.
The expected lower/upper limit criteria then agree at the same value. -/

open MeasureTheory Filter

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem fair_policies_from_power_tail (q : I→J→Site d) (g : Ω→PayoffField (Site d) I J)
    {M : ℝ} (hs : StandingHypotheses μ g M) (p : Space d) (v : ℝ)
    (htail : ∀ ε>0, ∀ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |(sampleGame q g ω p).average .fair n x-v|}≤1/(n:ℝ)^P) :
    ∀ᵐ ω ∂μ, ∀ origin : Site d,
      ∃ max : MaxPolicy I J, ∃ min : MinPolicy I J,
      (∀ op : MinPolicy I J, ∀ᵐ c ∂fairCoinLaw, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
        v-δ≤(sampleGame q g ω p).playTotal max op origin n c/n) ∧
      (∀ op : MaxPolicy I J, ∀ᵐ c ∂fairCoinLaw, ∀ δ>0, ∃ N : ℕ, ∀ n≥N,
        (sampleGame q g ω p).playTotal op min origin n c/n≤v+δ) := by
  letI : MetricSpace (Site d) := euclideanMetric d
  letI : PseudoMetricSpace (Site d) := (euclideanMetric d).toPseudoMetricSpace
  letI : Dist (Site d) := (euclideanMetric d).toPseudoMetricSpace.toDist
  let F := fun n x ω => (sampleGame q g ω p).average .fair n x
  let L := ∑ a : I×J, ‖embed (q a.1 a.2)‖
  obtain ⟨D,hD⟩ := exists_nat_gt L
  have hm (i : I) (j : J) : ‖embed (q i j)‖≤D := (Finset.single_le_sum
    (f := fun a : I×J => ‖embed (q a.1 a.2)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i,j))).trans hD.le
  let B := M+D*‖p‖
  have hB : 0≤B := add_nonneg hs.bound_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  filter_upwards [short_field_event F v htail,hs.bounded] with ω hω hpay origin
  let G := sampleGame q g ω p
  have hb : ∀ x i j, |G.reward x i j|≤B := sampleGame_bound q g ω p hpay hm
  have hv : |v|≤B := by
    by_contra! hv
    let e := (|v|-B)/2
    have he : 0<e := by dsimp [e]; linarith
    obtain ⟨T,hT⟩ := hω 0 e he
    have h := hT T le_rfl 0 (by simp [embed_zero])
    have h' := G.average_bound .fair hb (shortBlockLength_pos T) 0
    have ht := abs_add_le (v-G.average .fair (shortBlockLength T) 0) (G.average .fair (shortBlockLength T) 0)
    rw [sub_add_cancel,abs_sub_comm] at ht
    change |G.average .fair (shortBlockLength T) 0-v|≤e at h
    dsimp [e] at h
    linarith only [h,h',ht,hv]
  have hd : ∀ x i j, dist (G.next x i j) x≤D := by
    intro x i j
    change dist (embed (x+q i j)) (embed x)≤D
    rw [move_length]
    exact hm i j
  have hlim (ε : ℝ) (hε : 0<ε) : ∃ T : ℕ, ∀ t≥T, ∀ x, dist x origin≤D*t →
      |G.total .fair (shortBlockLength t) x-v*(shortBlockLength t)|≤ε*shortBlockLength t := by
    obtain ⟨A,hA⟩ := exists_nat_gt ((D:ℝ)+‖embed origin‖)
    obtain ⟨T,hT⟩ := hω A ε hε
    refine ⟨max T 1,fun t ht x hx => ?_⟩
    have ht' : (1:ℝ)≤t := by exact_mod_cast (show 1≤t by omega)
    have hdist : dist (embed x) 0≤A*t := by
      have h := dist_triangle (embed x) (embed origin) 0
      change dist (embed x) (embed origin)≤D*t at hx
      simp only [dist_zero_right] at h ⊢
      nlinarith [mul_le_mul_of_nonneg_left ht' (norm_nonneg (embed origin)),
        mul_le_mul_of_nonneg_right hA.le (Nat.cast_nonneg (α:=ℝ) t)]
    have h := hT t (by omega) x hdist
    have hlen : 0<(shortBlockLength t:ℝ) := by exact_mod_cast shortBlockLength_pos t
    change |G.average .fair (shortBlockLength t) x-v|≤ε at h
    unfold Game.average at h
    rw [show G.total .fair (shortBlockLength t) x/(shortBlockLength t:ℝ)-v=
      (G.total .fair (shortBlockLength t) x-v*shortBlockLength t)/(shortBlockLength t:ℝ) by field_simp,
      abs_div,abs_of_pos hlen,div_le_iff₀ hlen] at h
    exact h
  exact G.fair_short_policies origin hB hv hd hb hlim

end
end FiniteRange.Games
