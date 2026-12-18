import FiniteRange.Games.TreeBlock
import FiniteRange.Games.FunctionalMeanRate
import FiniteRange.Games.MeanBias

/-! O1: actual observed-tree Gaussian concentration and stationarity
imply the sharp logarithmic bias estimate for the normalized means. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace FiniteRange.Games

noncomputable section

variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype A] [Nonempty A] {d : ℕ}

namespace TurnTree

def tiltedTotal (tree : TurnTree A) (q : A → Site d) (p : Space d)
    (f : PayoffField (Site d) A Unit) (n : ℕ) (x : Site d) : ℝ :=
  tree.total q (fun y l => f y l ()-linearPotential p (q l)) n x

theorem tiltedTotal_measurable (tree : TurnTree A) (q : A → Site d) (p : Space d)
    (g : Ω → PayoffField (Site d) A Unit) (hg : Measurable g) (n : ℕ) (x : Site d) :
    Measurable (fun ω => tree.tiltedTotal q p (g ω) n x) := by
  apply tree.total_measurable q
  apply measurable_pi_iff.mpr
  intro y
  apply measurable_pi_iff.mpr
  intro l
  exact (((measurable_pi_apply ()).comp ((measurable_pi_apply l).comp ((measurable_pi_apply y).comp hg)))).sub_const _

theorem tiltedTotal_stationary (tree : TurnTree A) (q : A → Site d) (p : Space d)
    (g : Ω → PayoffField (Site d) A Unit) (hg : Measurable g) (hstat : Stationary μ g)
    (n : ℕ) (x z : Site d) :
    IdentDistrib (fun ω => tree.tiltedTotal q p (g ω) n x)
      (fun ω => tree.tiltedTotal q p (g ω) n (x+z)) μ μ := by
  have hshift : Measurable (fun ω x => g ω (x+z)) :=
    measurable_pi_iff.mpr (fun x => (measurable_pi_apply (x+z)).comp hg)
  let F : PayoffField (Site d) A Unit → ℝ := fun f => tree.tiltedTotal q p f n x
  have hF : Measurable F := tree.tiltedTotal_measurable q p id measurable_id n x
  refine ⟨(tree.tiltedTotal_measurable q p g hg n x).aemeasurable,
    (tree.tiltedTotal_measurable q p g hg n (x+z)).aemeasurable,?_⟩
  have htrans (ω : Ω) : tree.tiltedTotal q p (fun y => g ω (y+z)) n x=
      tree.tiltedTotal q p (g ω) n (x+z) := tree.total_translate q (fun y l => g ω y l ()-linearPotential p (q l)) z n x
  simp_rw [← htrans]
  change μ.map (F ∘ g)=μ.map (F ∘ fun ω y => g ω (y+z))
  rw [← Measure.map_map hF hg,← Measure.map_map hF hshift,hstat z]

end TurnTree

/-- Any actual tree evaluation satisfying a Gaussian bound has the same
quantitative deterministic mean limit as a strictly oriented matrix. -/
theorem tree_gaussian_mean_limit (tree : TurnTree A) (q : A → Site d) (p : Space d)
    (g : Ω → PayoffField (Site d) A Unit) (hg : Measurable g) (hs : Stationary μ g)
    (D : ℕ) (hD : ∀ l, ‖embed (q l)‖≤D) {M c : ℝ} (hM : 0≤M) (hc : 0<c)
    (hb : ∀ᵐ ω ∂μ, ∀ y l, |g ω y l ()-linearPotential p (q l)|≤M)
    (htail : ∀ n : ℕ, 0<n → ∀ x : Site d, ∀ s≥0,
      μ.real {ω | s< |tree.tiltedTotal q p (g ω) n x-
        ∫ ω', tree.tiltedTotal q p (g ω') n x ∂μ|}≤2*Real.exp (-c*s^2/n)) :
    ∃ v K : ℝ, 0≤K ∧
      (∀ n : ℕ, 0<n → ∀ x : Site d,
        |(∫ ω, tree.tiltedTotal q p (g ω) n x/n ∂μ)-v|≤K*Real.sqrt (Real.log (2*n)/n)) ∧
      (∀ ε>0, ∃ k : ℝ, 0<k ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Site d,
        μ.real {ω | ε< |tree.tiltedTotal q p (g ω) n x/n-v|}≤2*Real.exp (-k*n)) := by
  classical
  let F := fun n x ω => tree.tiltedTotal q p (g ω) n x
  let a := fun n => ∫ ω, F n 0 ω ∂μ
  have hF (n : ℕ) (x : Site d) : Measurable (F n x) := tree.tiltedTotal_measurable q p g hg n x
  have hbound : ∀ᵐ ω ∂μ, ∀ n x, |F n x ω|≤M*n := hb.mono fun ω hω n x => tree.total_bound q _ hω n x
  have hmean (n : ℕ) (x : Site d) : (∫ ω, F n x ω ∂μ)=a n := by
    simpa [F,a] using (tree.tiltedTotal_stationary q p g hg hs n 0 x).integral_eq.symm
  have hblock (n m : ℕ) :
      let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
      letI : Nonempty ↥(insert 0 S) := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
      |a (n+m)-a n-a m|≤∫ ω, finiteMax (fun x : ↥(insert 0 S) => |F m x ω-a m|) ∂μ := by
    let S := (latticeBall_finite (0:Site d) (D*n)).toFinset
    let T := insert 0 S
    letI : Nonempty ↥T := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
    let B := fun ω => finiteMax (fun x : ↥T => |F m x ω-a m|)
    change |a (n+m)-a n-a m|≤∫ ω, B ω ∂μ
    have hi (k : ℕ) : Integrable (F k 0) μ := Integrable.of_mem_Icc _ _ (hF k 0).aemeasurable
      (hbound.mono fun ω hω => abs_le.mp (hω k 0))
    have hBa : |a m|≤M*m := by
      simpa [a,Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (μ := μ) (f := F m 0)
        (hbound.mono fun ω hω => by simpa [Real.norm_eq_abs] using hω m 0)
    have hBm : Measurable B := measurable_finiteMax fun x => continuous_abs.measurable.comp ((hF m x).sub_const (a m))
    have hBbound : ∀ᵐ ω ∂μ, B ω ∈ Set.Icc 0 (2*M*m) := by
      filter_upwards [hbound] with ω hω
      refine ⟨(abs_nonneg _).trans (le_finiteMax (fun x : ↥T => |F m x ω-a m|)
        (Classical.choice inferInstance)), finiteMax_le _ _ ?_⟩
      intro y
      exact (abs_sub _ _).trans (by linarith only [hω m y,hBa])
    have hBi : Integrable B μ := Integrable.of_mem_Icc _ _ hBm.aemeasurable hBbound
    have hpoint (ω : Ω) : |F (n+m) 0 ω-F n 0 ω-a m|≤B ω := by
      apply tree.total_block_comparison q _ (D := D) hD n m 0 (a m) (B ω)
      intro y hy
      have hy' : y∈S := (latticeBall_finite (0:Site d) (D*n)).mem_toFinset.mpr hy
      exact le_finiteMax (fun y : ↥T => |F m y ω-a m|) ⟨y,Finset.mem_insert_of_mem hy'⟩
    have hI := ((hi (n+m)).sub (hi n)).sub (integrable_const (a m))
    calc
      _ = |∫ ω, F (n+m) 0 ω-F n 0 ω-a m ∂μ| := by
        congr 1
        symm
        have he : (∫ ω, F (n+m) 0 ω-F n 0 ω-a m ∂μ)=
            (∫ ω, F (n+m) 0 ω-F n 0 ω ∂μ)-∫ _ : Ω, a m ∂μ :=
          integral_sub ((hi (n+m)).sub (hi n)) (integrable_const (a m))
        rw [he,integral_sub (hi (n+m)) (hi n)]
        simp [a]
      _ ≤ ∫ ω, |F (n+m) 0 ω-F n 0 ω-a m| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
          (fun ω => F (n+m) 0 ω-F n 0 ω-a m)
      _ ≤ _ := integral_mono_ae hI.abs hBi (Filter.Eventually.of_forall hpoint)
  obtain ⟨C,hC,hadd⟩ := gaussian_totals_near_additive F hF D hM hc hbound hmean htail hblock
  obtain ⟨v,K,hK,hlim,hbias⟩ := log_near_additive_mean_limit a hC hadd
  refine ⟨v,K,hK,?_,?_⟩
  · intro n hn x
    change |(∫ ω, F n x ω/n ∂μ)-v|≤_
    rw [integral_div,hmean]
    exact hbias n hn
  · intro ε hε
    refine ⟨c*(ε/2)^2,by positivity,?_⟩
    have hclose := (Metric.tendsto_nhds.mp hlim) (ε/2) (by positivity)
    filter_upwards [hclose,eventually_ge_atTop 1] with n hn hn₁ x
    have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [Real.dist_eq] at hn
    have hsub : {ω | ε< |F n x ω/n-v|} ⊆
      {ω | ε/2*n< |F n x ω-∫ ω', F n x ω' ∂μ|} := by
      intro ω hω
      change ε< |F n x ω/n-v| at hω
      simp only [Set.mem_setOf_eq,hmean]
      have htri := abs_add_le (F n x ω/n-meanRate a n) (meanRate a n-v)
      rw [sub_add_sub_cancel] at htri
      have h := show ε/2< |F n x ω/n-meanRate a n| by linarith
      simp only [meanRate,← sub_div,abs_div,abs_of_pos hn'] at h
      exact (lt_div_iff₀ hn').mp h
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    apply (htail n (by omega) x (ε/2*n) (by positivity)).trans_eq
    congr 1
    congr 1
    field_simp

end
end FiniteRange.Games
