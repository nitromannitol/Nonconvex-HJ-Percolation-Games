import FiniteRange.Games.ContactStationary

/-! H2/H5: measurable local exceedance events for the normalized horizon,
and their translation-invariant probability under stationarity. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {Ω I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
local instance (priority := 2000) slopeEventMetric : MetricSpace (Site d) := euclideanMetric d
local instance (priority := 2000) slopeEventPseudoMetric : PseudoMetricSpace (Site d) := (euclideanMetric d).toPseudoMetricSpace
local instance (priority := 2000) slopeEventDist : Dist (Site d) := (euclideanMetric d).toPseudoMetricSpace.toDist

def horizonExceedance (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (p : Space d) (n : ℕ) (b R : ℝ) (center : Site d) : Set Ω :=
  {ω | ∃ x, dist x center ≤ R ∧ b ≤ (sampleGame moves g ω p).average rule n x}

/-- The entire ball event is determined by all site vectors in the ball
enlarged by one horizon's maximal propagation distance. -/
theorem horizonExceedance_local (moves : I → J → Site d)
    (g g' : Ω → PayoffField (Site d) I J) (rule : Rule) (p : Space d) (n : ℕ)
    (b R : ℝ) (center : Site d) {D : ℝ} (hD₀ : 0 ≤ D)
    (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D) (ω ω' : Ω)
    (hagree : ∀ x, dist x center ≤ R+D*n → g ω x = g' ω' x) :
    ω ∈ horizonExceedance moves g rule p n b R center ↔
      ω' ∈ horizonExceedance moves g' rule p n b R center := by
  have he (x : Site d) (hx : dist x center ≤ R) :
      (sampleGame moves g ω p).average rule n x =
      (sampleGame moves g' ω' p).average rule n x := by
    unfold Game.average Game.total
    rw [Game.evaluation_iterate,Game.evaluation_iterate]
    congr 1
    apply (sampleGame moves g ω p).iterate_local_congr (sampleGame moves g' ω' p)
      rule 1 1 hD₀ (lattice_move_bound moves hD) (fun _ _ _ => rfl)
    · intro y hy i j
      change g ω y i j-linearPotential p (moves i j) =
        g' ω' y i j-linearPotential p (moves i j)
      rw [hagree y (by linarith [dist_triangle y x center])]
    · intros
      rfl
  constructor
  · rintro ⟨x,hx,hb⟩
    exact ⟨x,hx,by rwa [← he x hx]⟩
  · rintro ⟨x,hx,hb⟩
    exact ⟨x,hx,by rwa [he x hx]⟩

variable [MeasurableSpace Ω]

theorem horizonExceedance_measurable (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (rule : Rule) (p : Space d) (n : ℕ)
    (b R : ℝ) (center : Site d) :
    MeasurableSet (horizonExceedance moves g rule p n b R center) := by
  let S := {x : Site d | dist x center ≤ R}
  have he : horizonExceedance moves g rule p n b R center =
      ⋃ x : S, {ω | b ≤ (sampleGame moves g ω p).average rule n x} := by
    ext ω
    simp only [horizonExceedance,Set.mem_setOf_eq,Set.mem_iUnion]
    exact ⟨fun ⟨x,hx,he⟩ => ⟨⟨x,hx⟩,he⟩,fun ⟨x,he⟩ => ⟨x,x.property,he⟩⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro x
  exact measurableSet_le measurable_const
    ((sample_evaluation_measurable moves g hg p rule 1 1 n x).div_const (n:ℝ))

omit [MeasurableSpace Ω] in
/-- Local event measurable in the sigma-field of the entire site vectors
in the enlarged ball, by replacing every other vector by zero. -/
theorem horizonExceedance_measurable_restriction
    (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (rule : Rule) (p : Space d) (n : ℕ) (b R : ℝ) (center : Site d) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : ∀ i j, ‖embed (moves i j)‖ ≤ D) :
    MeasurableSet[restrictionSigma g {x | dist x center ≤ R+D*n}]
      (horizonExceedance moves g rule p n b R center) := by
  classical
  let support := (lattice_finite_ball center (R+D*n)).toFinset
  have hs : ∀ x, x ∈ support ↔ dist x center ≤ R+D*n := fun x =>
    (lattice_finite_ball center (R+D*n)).mem_toFinset
  let E : Set (↥support → I → J → ℝ) :=
    horizonExceedance moves (extendPayoff support) rule p n b R center
  have hg : Measurable (extendPayoff support : (↥support → I → J → ℝ) → PayoffField (Site d) I J) := by
    apply measurable_pi_iff.mpr
    intro x
    apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    exact (extendPayoff_continuous support x i j).measurable
  have hE : MeasurableSet E := horizonExceedance_measurable moves _ hg rule p n b R center
  have he : horizonExceedance moves g rule p n b R center =
      (fun ω (x : ↥support) => g ω x) ⁻¹' E := by
    ext ω
    have hlocal := horizonExceedance_local moves g
      (fun ω => extendPayoff support (fun x => g ω x)) rule p n b R center hD₀ hD ω ω
      (fun x hx => by
        funext i j
        simp [extendPayoff,(hs x).mpr hx])
    exact hlocal
  have hset : (support : Set (Site d)) = {x | dist x center ≤ R+D*n} := by ext x; exact hs x
  rw [he,← hset]
  exact restrictPayoff_measurable support g hE

theorem horizonExceedance_probability_stationary (μ : Measure Ω)
    (moves : I → J → Site d) (g : Ω → PayoffField (Site d) I J)
    (hg : Measurable g) (hstat : Stationary μ g)
    (rule : Rule) (p : Space d) (n : ℕ) (b R : ℝ) (center : Site d) :
    μ.real (horizonExceedance moves g rule p n b R center) =
      μ.real (horizonExceedance moves g rule p n b R 0) := by
  let E : Set (PayoffField (Site d) I J) :=
    horizonExceedance moves id rule p n b R 0
  have hE : MeasurableSet E := horizonExceedance_measurable moves id measurable_id rule p n b R 0
  have hshift : Measurable (fun ω x => g ω (x+center)) :=
    measurable_pi_iff.mpr (fun x => (measurable_pi_apply (x+center)).comp hg)
  have htrans : (fun ω x => g ω (x+center)) ⁻¹' E =
      horizonExceedance moves g rule p n b R center := by
    ext ω
    change (∃ x : Site d, dist x 0 ≤ R ∧ b ≤
        (sampleGame moves (fun ω x => g ω (x+center)) ω p).average rule n x) ↔
      (∃ x : Site d, dist x center ≤ R ∧ b ≤ (sampleGame moves g ω p).average rule n x)
    simp only [Game.average,Game.total,evaluation_translate]
    constructor
    · rintro ⟨x,hx,hb⟩
      exact ⟨x+center,by
        have he := lattice_dist_translate x 0 center
        rw [zero_add] at he
        rwa [he],hb⟩
    · rintro ⟨x,hx,hb⟩
      exact ⟨x-center,by rw [← lattice_dist_translate (x-center) 0 center,sub_add_cancel,zero_add]; exact hx,
        by simpa only [sub_add_cancel] using hb⟩
  rw [← htrans,measureReal_def,← Measure.map_apply hshift hE,hstat center,Measure.map_apply hg hE,
    ← measureReal_def]
  rfl

end
end FiniteRange.Games
