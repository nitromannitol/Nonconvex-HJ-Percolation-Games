import FiniteRange.Games.Assembly.CoupledConclusion

/-! O5. The same sufficiently accurate approximation controls the
actual compact box exceptional probabilities for both evaluations. -/

open MeasureTheory Filter Topology Set FiniteRange.Shared
namespace FiniteRange.Games
open scoped LatticeDistance
noncomputable section

variable {d : ℕ} {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  (q : I→J→Site d) (g : Ω→PayoffField (Site d) I J)
  (G : ℕ→Ω→PayoffField (Site d) I J) (rule : Rule)
  {M D : ℝ} (hM : 0≤M) (hD : 0≤D) (hm : ∀ i j, ‖embed (q i j)‖≤D)
  (δ : ℕ→ℝ) (hδ : ∀ j, 0≤δ j)
  (hpay : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
  (herror : ∀ j, ∀ᵐ ω ∂μ, ∀ x i k, |g ω x i k-G j ω x i k|≤δ j)
  (hδlim : Tendsto δ atTop (𝓝 0))
  (h : moveSpan q→ℝ) (v : ℕ→moveSpan q→ℝ) (hv : ∀ j p, |v j p-h p|≤δ j)

include hM hD hm hδ hpay herror hδlim hv in
theorem coupled_box_tails (ε : ℝ) (hε : 0<ε) :
    ∃ j : ℕ, ∀ (origin : Site d) (Q : Set (moveSpan q)) (A : ℝ),
      let F := fun ω (p : Q) => translateGame q origin g ω p.val
      let F' := fun ω (p : Q) => translateGame q origin (G j) ω p.val
      (∀ᶠ n : ℕ in atTop, μ.real (horizonBad F rule 0 (fun p => h p.val) A ε n)≤
        μ.real (horizonBad F' rule 0 (fun p => v j p.val) A (ε/2) n)) ∧
      (∀ᶠ t : ℝ in atTop, μ.real (discountBad F rule 0 (fun p => h p.val) A ε t)≤
        μ.real (discountBad F' rule 0 (fun p => v j p.val) A (ε/2) t)) := by
  obtain ⟨j,hj⟩ := ((tendsto_order.mp hδlim).2 (ε/4) (by positivity)).exists
  have he := coupled_translate_errors q g G rule hM hD hm δ hδ hpay herror j
  refine ⟨j,fun origin Q A => ⟨?_,?_⟩⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [he] with ω heω hbad
    obtain ⟨p,x,hx,hbad⟩ := hbad
    refine ⟨p,x,hx,?_⟩
    have h₁ := (heω origin p.val x).1 n hn
    have h₂ := hv j p.val
    let a := (translateGame q origin g ω p.val).average rule n x
    let b := (translateGame q origin (G j) ω p.val).average rule n x
    change ε< |a-h p.val| at hbad
    change ε/2< |b-v j p.val|
    have ht := abs_add_le (a-b) ((b-v j p.val)+(v j p.val-h p.val))
    have ht' := abs_add_le (b-v j p.val) (v j p.val-h p.val)
    simp only [sub_add_sub_cancel] at ht ht'
    change |a-b|≤δ j at h₁
    linarith only [h₁,h₂,ht,ht',hj,hbad]
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht' : 0<t := zero_lt_one.trans_le ht
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [he] with ω heω hbad
    obtain ⟨p,x,hx,hbad⟩ := hbad
    refine ⟨p,x,hx,?_⟩
    have h₁ := (heω origin p.val x).2 (1/t) (by positivity : 0<1/t)
      ((div_le_iff₀ ht').mpr (by simpa using ht))
    have h₂ := hv j p.val
    let a := (translateGame q origin g ω p.val).discountValue rule (1/t) x
    let b := (translateGame q origin (G j) ω p.val).discountValue rule (1/t) x
    change ε< |a-h p.val| at hbad
    change ε/2< |b-v j p.val|
    have hh := abs_add_le (a-b) ((b-v j p.val)+(v j p.val-h p.val))
    have hh' := abs_add_le (b-v j p.val) (v j p.val-h p.val)
    simp only [sub_add_sub_cancel] at hh hh'
    change |a-b|≤δ j at h₁
    linarith only [h₁,h₂,hh,hh',hj,hbad]

include hM hD hm hδ hpay herror hδlim hv in
theorem coupled_strong_deviations
    (hs : ∀ j, StrongDeviations μ q (G j) rule (v j)) :
    StrongDeviations μ q g rule h := by
  intro x Q hQ i
  constructor
  · intro A hA ε hε
    obtain ⟨j,hj⟩ := coupled_box_tails q g G rule hM hD hm δ hδ hpay herror hδlim h v hv ε hε
    exact (TailKind.strong i).horizons.mono (hj x Q A).1 ((hs j x Q hQ i).1 A hA (ε/2) (half_pos hε))
  · intro A hA ε hε
    obtain ⟨j,hj⟩ := coupled_box_tails q g G rule hM hD hm δ hδ hpay herror hδlim h v hv ε hε
    exact ((TailKind.strong i).rate tendsto_id).mono (hj x Q A).2 ((hs j x Q hQ i).2 A hA (ε/2) (half_pos hε))

include hM hD hm hδ hpay herror hδlim hv in
theorem coupled_exponential_deviations
    (hs : ∀ j, ExponentialDeviations q μ (G j) rule (v j)) :
    ExponentialDeviations q μ g rule h := by
  intro x Q hQ
  constructor
  · intro A hA ε hε
    obtain ⟨j,hj⟩ := coupled_box_tails q g G rule hM hD hm δ hδ hpay herror hδlim h v hv ε hε
    obtain ⟨c,C,hc,hC,ht⟩ := (hs j x Q hQ).1 A hA (ε/2) (half_pos hε)
    exact ⟨c,C,hc,hC,((hj x Q A).1.and ht).mono fun _ hw => hw.1.trans hw.2⟩
  · intro A hA ε hε
    obtain ⟨j,hj⟩ := coupled_box_tails q g G rule hM hD hm δ hδ hpay herror hδlim h v hv ε hε
    obtain ⟨c,C,hc,hC,ht⟩ := (hs j x Q hQ).2 A hA (ε/2) (half_pos hε)
    exact ⟨c,C,hc,hC,((hj x Q A).2.and ht).mono fun _ hw => hw.1.trans hw.2⟩

include hM hD hm hδ hpay herror hδlim in
theorem coupled_G1 (hg : Measurable g)
    (hc : ∀ j, GameConvergence μ q (G j) rule (v j) D) :
    ∃ h : moveSpan q→ℝ, (∀ j p, |v j p-h p|≤δ j) ∧
      GameConvergence μ q g rule h D ∧
      ((∀ j, StrongDeviations μ q (G j) rule (v j)) → StrongDeviations μ q g rule h) ∧
      ((∀ j, ExponentialDeviations q μ (G j) rule (v j)) → ExponentialDeviations q μ g rule h) := by
  obtain ⟨u,hu,hc'⟩ := coupled_game_convergence q g G rule hM hD hm δ hδ hpay herror hg hδlim v hc
  exact ⟨u,hu,hc',coupled_strong_deviations q g G rule hM hD hm δ hδ hpay herror hδlim u v hu,
    coupled_exponential_deviations q g G rule hM hD hm δ hδ hpay herror hδlim u v hu⟩

end
end FiniteRange.Games
