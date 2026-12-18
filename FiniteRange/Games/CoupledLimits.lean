import FiniteRange.Games.Blocks
import FiniteRange.Games.RandomField

/-! O5: a uniform deterministic entry error in a coupling transfers
normalized values, qualitative proportional uniform limits, and any
fixed-tolerance tail bound from qualifying approximants. -/

open MeasureTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {d : ℕ}

theorem sampleGame_coupling_average (q : I → J → Site d)
    (g g' : Ω → PayoffField (Site d) I J) (ω : Ω) (p : Space d) (rule : Rule)
    {δ : ℝ} (hδ : ∀ x i j, |g ω x i j-g' ω x i j|≤δ)
    {n : ℕ} (hn : 0<n) (x : Site d) :
    |(sampleGame q g ω p).average rule n x-(sampleGame q g' ω p).average rule n x|≤δ := by
  apply (sampleGame q g ω p).average_perturbation (sampleGame q g' ω p) rule (fun _ _ _ => rfl) _ hn x
  intro y i j
  change |g ω y i j-linearPotential p (q i j)-(g' ω y i j-linearPotential p (q i j))|≤δ
  rw [show g ω y i j-linearPotential p (q i j)-(g' ω y i j-linearPotential p (q i j))=g ω y i j-g' ω y i j by ring]
  exact hδ y i j

theorem sampleGame_coupling_discount (q : I → J → Site d)
    (g g' : Ω → PayoffField (Site d) I J) (ω : Ω) (p : Space d) (rule : Rule)
    {M M' δ : ℝ} (hM : 0≤M) (hM' : 0≤M') (hδ₀ : 0≤δ)
    (hb : ∀ x i j, |(sampleGame q g ω p).reward x i j|≤M)
    (hb' : ∀ x i j, |(sampleGame q g' ω p).reward x i j|≤M')
    (hδ : ∀ x i j, |g ω x i j-g' ω x i j|≤δ)
    {rate : ℝ} (hr : 0<rate) (hr' : rate≤1) (x : Site d) :
    |(sampleGame q g ω p).discountValue rule rate x-(sampleGame q g' ω p).discountValue rule rate x|≤δ := by
  apply (sampleGame q g ω p).discountValue_perturbation (sampleGame q g' ω p) rule hr hr' hM hM' hδ₀ hb hb'
      (fun _ _ _ => rfl) _ x
  intro y i j
  change |g ω y i j-linearPotential p (q i j)-(g' ω y i j-linearPotential p (q i j))|≤δ
  rw [show g ω y i j-linearPotential p (q i j)-(g' ω y i j-linearPotential p (q i j))=g ω y i j-g' ω y i j by ring]
  exact hδ y i j

/-- Generic transfer over a nontrivial age/start filter. The error bounds
hold eventually on one countable common event. A deterministic limiting
value follows from the Cauchy comparison between the approximate limits. -/
theorem coupled_limit_transfer {A : Type*} (l : Filter A) [NeBot l]
    (F : Ω → A → ℝ) (G : ℕ → Ω → A → ℝ) (v : ℕ → ℝ)
    (δ : ℕ → ℝ) (hδ : ∀ j, 0≤δ j) (hδlim : Tendsto δ atTop (𝓝 0))
    (herror : ∀ j, ∀ᵐ ω ∂μ, ∀ᶠ a in l, |F ω a-G j ω a|≤δ j)
    (hlim : ∀ j, ∀ᵐ ω ∂μ, Tendsto (G j ω) l (𝓝 (v j))) :
    ∃ h : ℝ, Tendsto v atTop (𝓝 h) ∧ (∀ j, |v j-h|≤δ j)∧
      ∀ᵐ ω ∂μ, Tendsto (F ω) l (𝓝 h) := by
  have he (j k : ℕ) : |v j-v k|≤δ j+δ k := by
    obtain ⟨ω,hj,hk,hj',hk'⟩ := ((hlim j).and ((hlim k).and ((herror j).and (herror k)))).exists
    apply le_of_tendsto (hj.sub hk).abs
    filter_upwards [hj',hk'] with a ha hb
    rw [show G j ω a-G k ω a=-(F ω a-G j ω a)+(F ω a-G k ω a) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hc : CauchySeq v := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδlim).2 (ε/2) (by positivity))
    exact ⟨N,fun j hj k hk => by rw [Real.dist_eq]; linarith [he j k,hN j hj,hN k hk]⟩
  obtain ⟨h,hh⟩ := cauchySeq_tendsto_of_complete hc
  have hv (j : ℕ) : |v j-h|≤δ j := by
    have ht : Tendsto (fun k => |v j-v k|) atTop (𝓝 |v j-h|) := (tendsto_const_nhds.sub hh).abs
    have ht' : Tendsto (fun k => δ j+δ k) atTop (𝓝 (δ j+0)) := tendsto_const_nhds.add hδlim
    have h := le_of_tendsto_of_tendsto ht ht' (Eventually.of_forall (he j))
    simpa using h
  refine ⟨h,hh,hv,?_⟩
  filter_upwards [ae_all_iff.mpr herror,ae_all_iff.mpr hlim] with ω he' hlim'
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j,hj⟩ := ((tendsto_order.mp hδlim).2 (ε/4) (by positivity)).exists
  filter_upwards [he' j,Metric.tendsto_nhds.mp (hlim' j) (ε/2) (by positivity)] with a ha hb
  rw [Real.dist_eq] at hb ⊢
  rw [show F ω a-h=(F ω a-G j ω a)+((G j ω a-v j)+(v j-h)) by ring]
  have hc := abs_add_le (G j ω a-v j) (v j-h)
  exact (abs_add_le _ _).trans_lt (by linarith [hv j])

/-- For a fixed tolerance, choose one accurate approximating field.
This gives the same type of bound on the error probability, including
the strong and exponential classes, with that approximant's constants. -/
theorem coupled_tail_transfer {A : Type*} (F : Ω → A → ℝ) (G : ℕ → Ω → A → ℝ)
    (h : ℝ) (v : ℕ → ℝ) (δ : ℕ → ℝ) (hδlim : Tendsto δ atTop (𝓝 0))
    (hv : ∀ j, |v j-h|≤δ j)
    (herror : ∀ j, ∀ᵐ ω ∂μ, ∀ a, |F ω a-G j ω a|≤δ j)
    {ε : ℝ} (hε : 0<ε) :
    ∃ j : ℕ, ∀ S : Set A,
      μ.real {ω | ∃ a∈S, ε< |F ω a-h|}≤
      μ.real {ω | ∃ a∈S, ε/2< |G j ω a-v j|} := by
  obtain ⟨j,hj⟩ := ((tendsto_order.mp hδlim).2 (ε/4) (by positivity)).exists
  refine ⟨j,fun S => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)⟩
  filter_upwards [herror j] with ω hω hw
  obtain ⟨a,ha,hbad⟩ := hw
  refine ⟨a,ha,?_⟩
  have htri := abs_add_le (F ω a-G j ω a) ((G j ω a-v j)+(v j-h))
  have h' := abs_add_le (G j ω a-v j) (v j-h)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at htri
  rw [sub_add_sub_cancel] at h'
  linarith [hω a,hv j]

end
end FiniteRange.Games
