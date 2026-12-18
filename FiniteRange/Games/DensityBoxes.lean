import FiniteRange.Games.DensityGames
import FiniteRange.Games.MoveLattice

/-! G3 and G4: the actual proportional-box filters for horizons and
reciprocal discounts. Countable box factors, all rules, all densities,
and all compact tilt sets are combined on a single probability-one event. -/

open MeasureTheory Filter Topology Set

namespace FiniteRange.Games

noncomputable section

variable {Ω I J B : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

def proportionalFilter (l : Filter B) (w : B → ℝ) (A : ℕ) (d : ℕ) : Filter (B×Site d) :=
  Filter.comap Prod.fst l ⊓ 𝓟 {bx | dist (embed bx.2) 0≤A*w bx.1}

theorem eventually_proportionalFilter (l : Filter B) (w : B → ℝ) (A : ℕ) (P : B×Site d → Prop) :
    (∀ᶠ bx in proportionalFilter l w A d, P bx) ↔
      ∀ᶠ b in l, ∀ x : Site d, dist (embed x) 0≤A*w b → P (b,x) := by
  rw [proportionalFilter,eventually_inf_principal,eventually_comap]
  apply eventually_congr
  filter_upwards [] with b
  constructor
  · intro hb x hx
    exact hb (b,x) rfl hx
  · rintro hb ⟨a,x⟩ rfl hx
    exact hb x hx

theorem proportionalFilter_neBot (l : Filter B) [NeBot l] (w : B → ℝ) (A : ℕ)
    (hw : ∀ᶠ b in l, 0≤w b) : NeBot (proportionalFilter l w A d) := by
  apply comap_inf_principal_neBot_of_image_mem (inferInstance : NeBot l)
  filter_upwards [hw] with b hb
  exact ⟨(b,0),by simp [embed_zero,mul_nonneg (Nat.cast_nonneg _) hb],rfl⟩

/-- Common compact and proportional convergence at all densities and all
three orders, from actual fixed-density, fixed-slope convergence. -/
theorem game_density_proportional (q : I → J → Site d) (g : ℝ → Ω → PayoffField (Site d) I J)
    (hm : ∀ ω x i j, Monotone (fun θ => g θ ω x i j)) {M D : ℝ} (hM : 0≤M) (hD : 0≤D)
    (hpay : ∀ θ ω x i j, |g θ ω x i j|≤M) (hmove : ∀ i j, ‖embed (q i j)‖≤D)
    (v : Rule → ℝ → Space d → ℝ)
    (hconv : ∀ rule θ p (A : ℕ), ∀ᵐ ω ∂μ, ∀ ε>0,
      (∀ᶠ n : ℕ in atTop, ∀ x : Site d, dist (embed x) 0≤A*n →
        |(sampleGame q (g θ) ω p).average rule n x-v rule θ p|<ε) ∧
      (∀ᶠ t : ℝ in atTop, ∀ x : Site d, dist (embed x) 0≤A*t →
        |(sampleGame q (g θ) ω p).discountValue rule (1/t) x-v rule θ p|<ε)) :
    (∀ rule p, Monotone (fun θ => v rule θ p)) ∧
    (∀ rule θ p r, |v rule θ p-v rule θ r|≤D*dist p r) ∧
    ∀ᵐ ω ∂μ, ∀ rule θ (A : ℕ) (K : Set (Space d)), IsCompact K → ∀ ε>0,
      (∀ᶠ n : ℕ in atTop, ∀ x : Site d, dist (embed x) 0≤A*n → ∀ p∈K,
        |(sampleGame q (g θ) ω p).average rule n x-v rule θ p|<ε) ∧
      (∀ᶠ t : ℝ in atTop, ∀ x : Site d, dist (embed x) 0≤A*t → ∀ p∈K,
        |(sampleGame q (g θ) ω p).discountValue rule (1/t) x-v rule θ p|<ε) := by
  let lh (A : ℕ) : Filter (ℕ×Site d) := proportionalFilter atTop (fun n : ℕ => (n:ℝ)) A d
  let ld (A : ℕ) : Filter (ℝ×Site d) := proportionalFilter atTop id A d
  have h_horizon (rule : Rule) (A : ℕ) :
      (∀ p, Monotone (fun θ => v rule θ p)) ∧ (∀ θ p r, |v rule θ p-v rule θ r|≤D*dist p r) ∧
      ∀ᵐ ω ∂μ, ∀ θ (K : Set (Space d)), IsCompact K → ∀ ε>0,
        ∀ᶠ nx in lh A, ∀ p∈K, |(sampleGame q (g θ) ω p).average rule nx.1 nx.2-v rule θ p|<ε := by
    letI : NeBot (lh A) := proportionalFilter_neBot atTop (fun n : ℕ => (n:ℝ)) A
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    have hl : ∀ᶠ nx in lh A, 0<nx.1 := by
      rw [show lh A=proportionalFilter atTop (fun n : ℕ => (n:ℝ)) A d from rfl,eventually_proportionalFilter]
      filter_upwards [eventually_gt_atTop 0] with n hn x hx
      exact hn
    have hc (θ : ℝ) (p : Space d) : ∀ᵐ ω ∂μ,
        Tendsto (fun nx => (sampleGame q (g θ) ω p).average rule nx.1 nx.2) (lh A) (𝓝 (v rule θ p)) := by
      filter_upwards [hconv rule θ p A] with ω hω
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      rw [show lh A=proportionalFilter atTop (fun n : ℕ => (n:ℝ)) A d from rfl,eventually_proportionalFilter]
      simpa only [Real.dist_eq] using (hω ε hε).1
    exact game_density_horizon_compact q g hm rule (lh A) hl hD hmove (v rule) hc
  have h_discount (rule : Rule) (A : ℕ) :
      (∀ p, Monotone (fun θ => v rule θ p)) ∧ (∀ θ p r, |v rule θ p-v rule θ r|≤D*dist p r) ∧
      ∀ᵐ ω ∂μ, ∀ θ (K : Set (Space d)), IsCompact K → ∀ ε>0,
        ∀ᶠ tx in ld A, ∀ p∈K, |(sampleGame q (g θ) ω p).discountValue rule (1/tx.1) tx.2-v rule θ p|<ε := by
    letI : NeBot (ld A) := proportionalFilter_neBot atTop id A (eventually_ge_atTop (0:ℝ))
    have hc (θ : ℝ) (p : Space d) : ∀ᵐ ω ∂μ,
        Tendsto (fun tx => (sampleGame q (g θ) ω p).discountValue rule (1/tx.1) tx.2) (ld A) (𝓝 (v rule θ p)) := by
      filter_upwards [hconv rule θ p A] with ω hω
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      rw [show ld A=proportionalFilter atTop id A d from rfl,eventually_proportionalFilter]
      simpa only [Real.dist_eq,id_eq] using (hω ε hε).2
    have hlarge : ∀ᶠ tx in ld A, 1≤tx.1 := by
      rw [show ld A=proportionalFilter atTop id A d from rfl,eventually_proportionalFilter]
      filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht x hx
      exact ht
    -- Use the tail on t≥1 for the monotone squeeze; at smaller t the
    -- discount may be undefined by the game's convergence convention.
    let F := fun ω θ p (tx : ℝ×Site d) =>
      (sampleGame q (g θ) ω p).discountValue rule (1/max 1 tx.1) tx.2
    have hF (θ : ℝ) (p : Space d) : ∀ᵐ ω ∂μ, Tendsto (F ω θ p) (ld A) (𝓝 (v rule θ p)) := by
      filter_upwards [hc θ p] with ω hω
      apply hω.congr'
      filter_upwards [hlarge] with tx ht
      simp [F,max_eq_right ht]
    have hfmono : ∀ ω p tx, Monotone (fun θ => F ω θ p tx) := by
      intro ω p tx θ θ' h
      have ht : 0<max (1:ℝ) tx.1 := zero_lt_one.trans_le (le_max_left _ _)
      have hr : 1/max (1:ℝ) tx.1≤1 := (div_le_one ht).mpr (le_max_left _ _)
      apply Game.discount_reward_mono _ _ rule (by positivity) hr
        (add_nonneg hM (mul_nonneg hD (norm_nonneg p)))
        (sampleGame_bound q (g θ) ω p (hpay θ ω) hmove)
        (sampleGame_bound q (g θ') ω p (hpay θ' ω) hmove) (fun _ _ _ => rfl)
      intro x i j
      exact sub_le_sub_right (hm ω x i j h) _
    have hfLip : ∀ ω θ, ∀ᶠ tx in ld A, ∀ p r, |F ω θ p tx-F ω θ r tx|≤D*dist p r := by
      intro ω θ
      exact Eventually.of_forall fun tx p r => by
        have ht : 0<max (1:ℝ) tx.1 := zero_lt_one.trans_le (le_max_left _ _)
        rw [dist_eq_norm]
        exact discount_tilt_lipschitz q (g θ) ω p r hM hD (hpay θ ω) hmove rule
          (by positivity) ((div_le_one ht).mpr (le_max_left _ _)) tx.2
    obtain ⟨hmon,hLip,ha⟩ := density_tilt_common_event (ld A) F (v rule) hD hfmono hfLip hF
    refine ⟨hmon,hLip,?_⟩
    filter_upwards [ha] with ω hω θ K hK ε hε
    filter_upwards [hω θ K hK ε hε,hlarge] with tx htx ht p hp
    simpa [F,max_eq_right ht] using htx p hp
  refine ⟨fun rule => (h_horizon rule 0).1,fun rule => (h_horizon rule 0).2.1,?_⟩
  let encode : Rule → ℕ := fun r => match r with | .maxFirst => 0 | .minFirst => 1 | .fair => 2
  letI : Countable Rule := Function.Injective.countable (f := encode) (by intro a b h; cases a <;> cases b <;> first | rfl | norm_num [encode] at h)
  have hH := ae_all_iff.mpr (fun rule : Rule => ae_all_iff.mpr (fun A : ℕ => (h_horizon rule A).2.2))
  have hD' := ae_all_iff.mpr (fun rule : Rule => ae_all_iff.mpr (fun A : ℕ => (h_discount rule A).2.2))
  filter_upwards [hH,hD'] with ω hω hω' rule θ A K hK ε hε
  constructor
  · exact (eventually_proportionalFilter atTop (fun n : ℕ => (n:ℝ)) A _).mp (hω rule A θ K hK ε hε)
  · exact (eventually_proportionalFilter atTop id A _).mp (hω' rule A θ K hK ε hε)

end
end FiniteRange.Games
