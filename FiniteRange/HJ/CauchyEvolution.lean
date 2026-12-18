import FiniteRange.HJ.BoundedPerron
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace FiniteRange.HJ

open Set Filter
open scoped Topology

variable {d : ℕ}

/-- X2 in the fixed-Hamiltonian positive-time case of D2. -/
def StabilityX2 (d : ℕ) : Prop :=
  ∀ (H : Hamiltonian d), Continuous (Function.uncurry H) →
    ∀ (u : ℕ → SpaceTime d → ℝ) (v : SpaceTime d → ℝ),
      (∀ n, IsViscositySolution H (positiveTime d) (u n)) →
      TendstoLocallyUniformlyOn u v atTop (positiveTime d) →
      IsViscositySolution H (positiveTime d) v

/-- X9, the uniform approximation consequence of smoothing a uniformly
continuous datum on the whole Euclidean space. The datum may be unbounded. -/
def ApproximationX9 (d : ℕ) : Prop :=
  ∀ g : Space d → ℝ, UniformContinuous g → ∀ ε > (0:ℝ),
    ∃ (f : Space d → ℝ) (P : ℝ), 0 ≤ P ∧ SpatialLipschitz P f ∧
      ∀ x, |f x-g x| ≤ ε

/-- A Cauchy solution for which both orders of comparison with any Cauchy
solution of the same equation have been proved. -/
structure ComparableSolution (H : Hamiltonian d) (g : Space d → ℝ) (u : SpaceTime d → ℝ) : Prop where
  solves : IsCauchySolution H g u
  orderLeft : ∀ (f : Space d → ℝ) (w : SpaceTime d → ℝ), IsCauchySolution H f w →
    (∀ x, g x ≤ f x) → ∀ x t, 0 ≤ t → u (x,t) ≤ w (x,t)
  orderRight : ∀ (f : Space d → ℝ) (w : SpaceTime d → ℝ), IsCauchySolution H f w →
    (∀ x, f x ≤ g x) → ∀ x t, 0 ≤ t → w (x,t) ≤ u (x,t)

theorem comparable_of_lipschitz {H : Hamiltonian d} {g : Space d → ℝ} {u : SpaceTime d → ℝ}
    {L : ℝ} (hL : 0 ≤ L)
    (hHx : UniformSpatialContinuityOn H {p | ‖p‖ ≤ L+1})
    (hHp : UniformMomentumContinuityOn H {p | ‖p‖ ≤ L+1})
    (hu : IsCauchySolution H g u)
    (hLip : ∀ t ≥ 0, SpatialLipschitz L (fun x => u (x,t))) :
    ComparableSolution H g u :=
  ⟨hu,fun _ _ hw hbase => cauchy_order_lipschitz hL hHx hHp hu hw hbase (Or.inl hLip),
    fun _ _ hw hbase => cauchy_order_lipschitz hL hHx hHp hw hu hbase (Or.inr hLip)⟩

theorem comparable_of_global {H : Hamiltonian d} {g : Space d → ℝ} {u : SpaceTime d → ℝ}
    (hHx : UniformSpatialContinuityOn H Set.univ)
    (hHp : UniformMomentumContinuityOn H Set.univ)
    (hu : IsCauchySolution H g u) :
    ComparableSolution H g u :=
  ⟨hu,fun _ _ hw hbase => cauchy_order_global hHx hHp hu hw hbase,
    fun _ _ hw hbase => cauchy_order_global hHx hHp hw hu hbase⟩

/-- One-sided contraction for the comparable solution, allowing any real
upper bound on the initial difference, even when it is negative. -/
theorem ComparableSolution.oneSidedContraction {H : Hamiltonian d} {g f : Space d → ℝ}
    {u w : SpaceTime d → ℝ} (hu : ComparableSolution H g u) (hw : IsCauchySolution H f w)
    {e : ℝ} (he : ∀ x, g x-f x ≤ e) :
    ∀ x t, 0 ≤ t → u (x,t)-w (x,t) ≤ e := by
  intro x t ht
  have hl := hu.orderLeft (fun y => w (y,0)+e) (fun z => w (z.1,z.2+0)+e)
    (cauchy_translate hw le_rfl e) (fun y => by
      rw [hw.2.1]
      linarith [he y]) x t ht
  simp only [add_zero] at hl
  linarith

/-- Contraction where just one of the two solutions is comparable. -/
theorem comparable_contraction {H : Hamiltonian d} {g f : Space d → ℝ}
    {u w : SpaceTime d → ℝ} (hu : ComparableSolution H g u) (hw : IsCauchySolution H f w)
    {e : ℝ} (he : ∀ x, |g x-f x| ≤ e) :
    ∀ x t, 0 ≤ t → |u (x,t)-w (x,t)| ≤ e := by
  intro x t ht
  have hl := hu.orderLeft (fun y => w (y,0)+e) (fun z => w (z.1,z.2+0)+e)
    (cauchy_translate hw le_rfl e) (fun y => by
      rw [hw.2.1]
      linarith [(abs_le.mp (he y)).2]) x t ht
  have hr := hu.orderRight (fun y => w (y,0)+(-e)) (fun z => w (z.1,z.2+0)+(-e))
    (cauchy_translate hw le_rfl (-e)) (fun y => by
      rw [hw.2.1]
      linarith [(abs_le.mp (he y)).1]) x t ht
  simp only [add_zero] at hl hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- D2 extension to arbitrary uniformly continuous data via contraction,
the uniform approximation and the fixed-operator stability theorem.
The limiting solution is compared against every other Cauchy solution. -/
theorem cauchy_of_lipschitz_approximation (X2 : StabilityX2 d) (X9 : ApproximationX9 d)
    (H : Hamiltonian d) (hH : Continuous (Function.uncurry H))
    (hLip : ∀ g : Space d → ℝ, ∀ P ≥ 0, SpatialLipschitz P g →
      ∃ u, ComparableSolution H g u)
    (g : Space d → ℝ) (hg : UniformContinuous g) :
    ∃ u, ComparableSolution H g u := by
  let e : ℕ → ℝ := fun n => 1/(n+1:ℝ)
  have he : ∀ n, 0 < e n := fun n => by dsimp [e]; positivity
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f P hP hf hfg using fun n : ℕ => X9 g hg (e n) (he n)
  choose U hU using fun n => hLip (f n) (P n) (hP n) (hf n)
  have hcon : ∀ n m x t, 0 ≤ t → |U n (x,t)-U m (x,t)| ≤ e n+e m := by
    intro n m x t ht
    apply comparable_contraction (hU n) (hU m).solves _ x t ht
    intro y
    exact (abs_sub_le (f n y) (g y) (f m y)).trans
      (add_le_add (hfg n y) (by rw [abs_sub_comm]; exact hfg m y))
  have hc : ∀ z : SpaceTime d, 0 ≤ z.2 → CauchySeq (fun n => U n z) := by
    intro z hz
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.mp (het.eventually (Iio_mem_nhds (half_pos hδ)))
    refine ⟨N,?_⟩
    intro m hm n hn
    rw [Real.dist_eq]
    exact (hcon m n z.1 z.2 hz).trans_lt (by linarith [hN m hm,hN n hn])
  have hl : ∀ z : SpaceTime d, ∃ a : ℝ, (0 ≤ z.2 → Tendsto (fun n => U n z) atTop (𝓝 a)) := by
    intro z
    by_cases hz : 0 ≤ z.2
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc z hz)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose u hu using hl
  have hdist : ∀ n (z : SpaceTime d), 0 ≤ z.2 → |u z-U n z| ≤ e n := by
    intro n z hz
    have ht : Tendsto (fun m => |U m z-U n z|) atTop (𝓝 |u z-U n z|) :=
      (hu z hz).sub_const _ |>.abs
    have ht' : Tendsto (fun m => e m+e n) atTop (𝓝 (e n)) := by simpa using het.add_const (e n)
    exact le_of_tendsto_of_tendsto' ht ht' (fun m => hcon m n z.1 z.2 hz)
  have hunif : ∀ T ≥ 0, TendstoUniformlyOn U u atTop (closedStrip d T) := by
    intro T hT
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [het.eventually (Iio_mem_nhds hδ)] with n hn z hz
    rw [Real.dist_eq]
    exact (hdist n z hz.2.1).trans_lt hn
  have hupos : TendstoUniformlyOn U u atTop (positiveTime d) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [het.eventually (Iio_mem_nhds hδ)] with n hn z hz
    rw [Real.dist_eq]
    exact (hdist n z hz.2.le).trans_lt hn
  have hsol := X2 H hH U u (fun n => (hU n).solves.1) hupos.tendstoLocallyUniformlyOn
  have htrace : ∀ x, u (x,0)=g x := by
    intro x
    have hft : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [het.eventually (Iio_mem_nhds hδ)] with n hn
      rw [Real.dist_eq]
      exact (hfg n x).trans_lt hn
    have hut := hu (x,0) le_rfl
    have heq : (fun n => U n (x,0)) = fun n => f n x := funext fun n => (hU n).solves.2.1 x
    rw [heq] at hut
    exact tendsto_nhds_unique hut hft
  have huc : ∀ T ≥ 0, UniformContinuousOn u (closedStrip d T) := fun T hT =>
    (hunif T hT).uniformContinuousOn
      (Frequently.of_forall fun n => (hU n).solves.2.2 T hT)
  refine ⟨u,⟨hsol,htrace,huc⟩,?_,?_⟩
  · intro k w hw hord x t ht
    have hi : ∀ n, U n (x,t) ≤ w (x,t)+e n := by
      intro n
      have hh := (hU n).orderLeft _ _ (cauchy_translate hw le_rfl (e n))
        (fun y => by rw [hw.2.1]; linarith [(abs_le.mp (hfg n y)).2,hord y]) x t ht
      simpa using hh
    exact le_of_tendsto_of_tendsto' (hu (x,t) ht) (by simpa using het.const_add (w (x,t))) hi
  · intro k w hw hord x t ht
    have hi : ∀ n, w (x,t)-e n ≤ U n (x,t) := by
      intro n
      have hh := (hU n).orderRight _ _ (cauchy_translate hw le_rfl (-e n))
        (fun y => by rw [hw.2.1]; linarith [(abs_le.mp (hfg n y)).1,hord y]) x t ht
      simpa [sub_eq_add_neg] using hh
    exact le_of_tendsto_of_tendsto' (by simpa using tendsto_const_nhds.sub het) (hu (x,t) ht) hi

/-- D2 constructs the evolution from the comparable solutions; all
nonnegative-time values are uniquely determined. -/
theorem evolution_of_comparable {H : Hamiltonian d}
    (h : ∀ g : Space d → ℝ, UniformContinuous g → ∃ u, ComparableSolution H g u) :
    ∃ S : Evolution d, SolvesCauchy H S ∧ AddsConstants S ∧ IsEvolutionSemigroup S ∧
      (∀ g f, UniformContinuous g → UniformContinuous f → ∀ e,
        (∀ x, |g x-f x| ≤ e) → ∀ x t, 0 ≤ t → |S t g x-S t f x| ≤ e) := by
  classical
  let U : (Space d → ℝ) → SpaceTime d → ℝ :=
    fun g => if hg : UniformContinuous g then Classical.choose (h g hg) else fun _ => 0
  have hU : ∀ g (hg : UniformContinuous g), ComparableSolution H g (U g) := by
    intro g hg
    simpa [U,hg] using Classical.choose_spec (h g hg)
  let S : Evolution d := fun t g x => U g (x,t)
  have hsol : SolvesCauchy H S := fun g hg => (hU g hg).solves
  have huniq : ∀ g (hg : UniformContinuous g) u, IsCauchySolution H g u →
      ∀ x t, 0 ≤ t → S t g x=u (x,t) := by
    intro g hg u hu x t ht
    exact le_antisymm ((hU g hg).orderLeft _ _ hu (fun _ => le_rfl) x t ht)
      ((hU g hg).orderRight _ _ hu (fun _ => le_rfl) x t ht)
  have hadd : AddsConstants S := by
    intro t ht g hg c
    have he : IsCauchySolution H (fun x => g x+c) (fun z => U g z+c) := by
      have hh := cauchy_translate (hU g hg).solves le_rfl c
      have ht' : (fun x => U g (x,0)+c) = fun x => g x+c := by
        funext x
        rw [(hU g hg).solves.2.1]
      simpa only [ht',add_zero] using hh
    funext x
    exact huniq _ (hg.add uniformContinuous_const) _ he x t ht
  refine ⟨S,hsol,hadd,⟨?_,?_⟩,?_⟩
  · intro g hg
    funext x
    exact (hsol g hg).2.1 x
  · intro s t hs ht g hg
    have hslice : UniformContinuous (S s g) := by
      have hm : MapsTo (fun x : Space d => (x,s)) univ (closedStrip d s) :=
        fun x _ => ⟨Set.mem_univ _,hs,le_rfl⟩
      have hc := (hsol g hg).2.2 s hs
      exact uniformContinuousOn_univ.mp (hc.comp
        ((uniformContinuous_id.prodMk uniformContinuous_const).uniformContinuousOn) hm)
    have he : IsCauchySolution H (S s g) (fun z => U g (z.1,z.2+s)) := by
      simpa only [add_zero] using cauchy_translate (hU g hg).solves hs 0
    funext x
    have hh := huniq (S s g) hslice _ he x t ht
    simpa [S,add_comm t s] using hh
  · intro g f hg hf e he x t ht
    exact comparable_contraction (hU g hg) (hU f hf).solves he x t ht

end FiniteRange.HJ
