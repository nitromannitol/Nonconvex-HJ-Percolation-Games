import FiniteRange.Games.MeanRate
import FiniteRange.Games.MeanBias
import FiniteRange.Games.ProportionalTail

/-! O1 and O3: the actual oriented normalized expectations converge with
the dyadic logarithmic rate. Gaussian concentration yields their
fixed-tolerance exponential deviation estimate and proportional-box limit. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {d : ℕ}

theorem oriented_mean_limit (q : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hs : Stationary μ g) (p : Space d) (rule : Rule)
    (D : ℕ) (hD : ∀ i j, ‖embed (q i j)‖≤D) {M c : ℝ} (hM : 0≤M) (hc : 0<c)
    (hb : ∀ᵐ ω ∂μ, ∀ y i j, |g ω y i j-linearPotential p (q i j)|≤M)
    (htail : ∀ n : ℕ, 0<n → ∀ x : Site d, ∀ s≥0,
      μ.real {ω | s< |(sampleGame q g ω p).total rule n x-
        ∫ ω', (sampleGame q g ω' p).total rule n x ∂μ|}≤2*Real.exp (-c*s^2/n)) :
    ∃ v K : ℝ, 0≤K ∧
      (∀ n : ℕ, 0<n → ∀ x : Site d,
        |(∫ ω, (sampleGame q g ω p).average rule n x ∂μ)-v|≤K*Real.sqrt (Real.log (2*n)/n)) ∧
      (∀ ε>0, ∃ k : ℝ, 0<k ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-v|}≤2*Real.exp (-k*n)) ∧
      (∀ᵐ ω ∂μ, ∀ D' : ℕ, ∀ ε>0, ∃ N : ℕ, ∀ n≥N, ∀ x : Site d,
        dist (embed x) 0≤D'*n → |(sampleGame q g ω p).average rule n x-v|≤ε) := by
  let a := fun n => ∫ ω, (sampleGame q g ω p).total rule n 0 ∂μ
  obtain ⟨C,hC,hadd⟩ := gaussian_mean_near_additive q g hg hs p rule D hD hM hc hb htail
  obtain ⟨v,K,hK,hlim,hbias⟩ := log_near_additive_mean_limit a hC hadd
  have hmean (n : ℕ) (x : Site d) :
      (∫ ω, (sampleGame q g ω p).total rule n x ∂μ)=a n := by
    simpa [a,Game.total] using (evaluation_stationary μ q g hg hs p rule 1 1 n 0 x).integral_eq.symm
  have ha (n : ℕ) (x : Site d) :
      (∫ ω, (sampleGame q g ω p).average rule n x ∂μ)=meanRate a n := by
    simp only [Game.average,integral_div,hmean,meanRate]
  have ht (ε : ℝ) (hε : 0<ε) : ∃ k : ℝ, 0<k ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
      μ.real {ω | ε< |(sampleGame q g ω p).average rule n x-v|}≤2*Real.exp (-k*n) := by
    refine ⟨c*(ε/2)^2,by positivity,?_⟩
    have hclose := (Metric.tendsto_nhds.mp hlim) (ε/2) (by positivity)
    filter_upwards [hclose,eventually_ge_atTop 1] with n hn hn₁ x
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Real.dist_eq] at hn
    have hsub : {ω | ε< |(sampleGame q g ω p).average rule n x-v|} ⊆
      {ω | ε/2*n< |(sampleGame q g ω p).total rule n x-
        ∫ ω', (sampleGame q g ω' p).total rule n x ∂μ|} := by
      intro ω hω
      change ε< |(sampleGame q g ω p).average rule n x-v| at hω
      simp only [Set.mem_setOf_eq,hmean]
      have htri := abs_add_le ((sampleGame q g ω p).average rule n x-meanRate a n) (meanRate a n-v)
      rw [sub_add_sub_cancel] at htri
      have h := show ε/2< |(sampleGame q g ω p).average rule n x-meanRate a n| by linarith
      simp only [Game.average,meanRate,← sub_div,abs_div,abs_of_pos hn'] at h
      exact (lt_div_iff₀ hn').mp h
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    apply (htail n (by omega) x (ε/2*n) (by positivity)).trans_eq
    congr 1
    congr 1
    field_simp
  refine ⟨v,K,hK,fun n hn x => by rw [ha]; exact hbias n hn,ht,?_⟩
  apply uniform_horizon_ae_from_exp q g p rule v
  intro ε hε
  obtain ⟨k,hk,ht'⟩ := ht ε hε
  exact ⟨k,2,hk,by norm_num,ht'⟩

end
end FiniteRange.Games
