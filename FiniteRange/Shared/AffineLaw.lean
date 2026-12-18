import FiniteRange.Shared.Levels
import FiniteRange.Shared.CommonEvent
import FiniteRange.HJ.Rescaling

/-! Applying A0/A1 to affine decreases. The estimates in this file are
deterministic reductions from D8 and single-site stationarity from D3.
They also apply to the reflected process, without coercivity. -/
open Filter Set MeasureTheory Topology
namespace FiniteRange.Shared
noncomputable section
variable {d l : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
local notation "V" => EuclideanSpace ℝ (Fin d)

abbrev Observation (d : ℕ) (Ω : Type*) := EuclideanSpace ℝ (Fin d) →
  ℝ → EuclideanSpace ℝ (Fin d) → Ω → ℝ

def origin (X : Observation d Ω) (p : V) (z : ℝ × Ω) := X p z.1 0 z.2

def levelU (hl : l ≠ 0) (X : Observation d Ω) (p : V) :=
  upper ((strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl).good μ) (origin X p)

def levelV (hl : l ≠ 0) (X : Observation d Ω) (p : V) :=
  lower ((strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl).good μ) (origin X p)

/-- Fixed-slope bounds, stationarity for Borel tests, and the two D8 moduli. -/
structure AffineLaw (X : Observation d Ω) : Prop where
  bounded : ∀ p, ∃ B, ∀ t > 0, ∀ x ω, |X p t x ω| ≤ B
  stationary : ∀ p t, 0 < t → ∀ x (s : Set ℝ), MeasurableSet s →
    μ (X p t x ⁻¹' s) = μ (X p t 0 ⁻¹' s)
  moduli : ∀ P ≥ (1 : ℝ), ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧
    (∀ p, ‖p‖ ≤ P → ∀ t > 0, ∀ u ∈ Icc t (2*t), ∀ x y ω,
      |X p u x ω - X p t y ω| ≤ C * (dist x y + u - t) / t) ∧
    (∀ t > 0, ∀ x ω p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
      |X p t x ω - X q t x ω| ≤ M * dist p q)

variable {μ} {X : Observation d Ω}

theorem AffineLaw.bounded_origin (h : AffineLaw μ X) (R : Rate (atTop : Filter ℝ))
    (p : V) : TailBound (R.good μ) (origin X p) := by
  obtain ⟨B,hB⟩ := h.bounded p
  have hb := R.of_eventually μ (P := fun t ω => |X p t 0 ω| ≤ B)
    ((eventually_gt_atTop 0).mono fun t ht => hB t ht 0)
  exact ⟨⟨-B,hb.mono fun _ hi => (abs_le.mp hi).1⟩,
    ⟨B,hb.mono fun _ hi => (abs_le.mp hi).2⟩⟩

theorem AffineLaw.slopes (h : AffineLaw μ X) (R : Rate (atTop : Filter ℝ)) :
    EquiSlopes (R.good μ) (origin X) := by
  intro P hP
  obtain ⟨_,M,_,hM,_,hm⟩ := h.moduli P hP
  exact ⟨M,hM,R.of_eventually μ (P := fun t ω => ∀ p q, ‖p‖ ≤ P → ‖q‖ ≤ P →
    |X p t 0 ω - X q t 0 ω| ≤ M * dist p q)
    ((eventually_gt_atTop 0).mono fun t ht => hm t ht 0)⟩

theorem AffineLaw.levels (h : AffineLaw μ X) (hl : l ≠ 0) :
    Continuous (levelU μ hl X) ∧ Continuous (levelV μ hl X) ∧
    ∀ p, levelV μ hl X p ≤ levelU μ hl X p := by
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  have hC := continuous_levels (h.bounded_origin R) (h.slopes R)
  exact ⟨hC.1,hC.2,fun p => lower_le_upper (h.bounded_origin R p) (h.bounded_origin R p)
    (Eventually.of_forall fun _ => le_rfl)⟩

theorem AffineLaw.upper_later (h : AffineLaw μ X) (hl : l ≠ 0)
    {Q : Set V} (hQ : IsCompact Q) {f : Q → ℝ} (hf : Continuous f)
    (gap : ∀ p : Q, levelU μ hl X p < f p)
    {β ν : ℝ} (hβ : 0 ≤ β) (hν : 0 ≤ ν) :
    LogTail l (fun t => μ.real {ω | ∃ u ≥ t, ∃ x : V,
      ‖x‖ ≤ β*u^ν ∧ ∃ p : Q, f p < X p u x ω}) := by
  letI := isCompact_iff_compactSpace.mp hQ
  obtain ⟨P,hP⟩ := hQ.bddAbove_image continuous_norm.continuousOn
  have hq (q : Q) : ‖q.val‖ ≤ max 1 P :=
    (hP (mem_image_of_mem _ q.property)).trans (le_max_right _ _)
  obtain ⟨C,M,hC,_,hc,hm⟩ := h.moduli (max 1 P) (le_max_left _ _)
  refine later_compact hl hβ hν (fun p : Q => X p) (M := M) hC ?_ ?_ ?_ hf ?_
  · intro p t ht x a
    exact congrArg ENNReal.toReal (h.stationary p t ht x (Ioi a) measurableSet_Ioi)
  · intro p t ht u hu x y ω
    exact (le_abs_self _).trans (hc p (hq p) t ht u hu x y ω)
  · intro t ht x ω p q
    have hm' := (abs_le.mp (hm t ht x ω p q (hq p) (hq q))).2
    exact sub_le_iff_le_add'.mp hm'
  intro p
  obtain ⟨a,ha,ha'⟩ := exists_between (gap p)
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  exact ⟨a,ha',(R.upper_iff μ).mp ((h.bounded_origin R p).upper_eventually ha)⟩

def flip (X : Observation d Ω) : Observation d Ω := fun p t x ω => -X p t x ω

omit [IsProbabilityMeasure μ] in
theorem AffineLaw.flip (h : AffineLaw μ X) : AffineLaw μ (FiniteRange.Shared.flip X) := by
  constructor
  · intro p
    obtain ⟨B,hB⟩ := h.bounded p
    exact ⟨B,fun t ht x ω => by simpa [FiniteRange.Shared.flip] using hB t ht x ω⟩
  · intro p t ht x s hs
    exact h.stationary p t ht x ((fun v : ℝ => -v) ⁻¹' s) (measurable_neg hs)
  intro P hP
  obtain ⟨C,M,hC,hM,hm,hL⟩ := h.moduli P hP
  refine ⟨C,M,hC,hM,?_,?_⟩
  · intro p hp t ht u hu x y ω
    simp only [FiniteRange.Shared.flip, neg_sub_neg, abs_sub_comm (X p t y ω)]
    exact hm p hp t ht u hu x y ω
  intro t ht x ω p q hp hq
  simp only [FiniteRange.Shared.flip, neg_sub_neg, abs_sub_comm (X q t x ω)]
  exact hL t ht x ω p q hp hq

theorem AffineLaw.lower_later (h : AffineLaw μ X) (hl : l ≠ 0)
    {Q : Set V} (hQ : IsCompact Q) {f : Q → ℝ} (hf : Continuous f)
    (gap : ∀ p : Q, f p < levelV μ hl X p)
    {β ν : ℝ} (hβ : 0 ≤ β) (hν : 0 ≤ ν) :
    LogTail l (fun t => μ.real {ω | ∃ u ≥ t, ∃ x : V,
      ‖x‖ ≤ β*u^ν ∧ ∃ p : Q, X p u x ω < f p}) := by
  let R := strong (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id) hl
  have gap' : ∀ p : Q, levelU μ hl (FiniteRange.Shared.flip X) p < -f p := by
    intro p
    have he : levelU μ hl (FiniteRange.Shared.flip X) p = -levelV μ hl X p :=
      upper_neg (h.bounded_origin R p)
    rw [he]
    exact neg_lt_neg (gap p)
  simpa only [FiniteRange.Shared.flip, Pi.neg_apply, neg_lt_neg_iff] using
    h.flip.upper_later hl hQ hf.neg gap' hβ hν

theorem AffineLaw.abs_later (h : AffineLaw μ X) (hl : l ≠ 0)
    {U : V → ℝ} (hU : levelU μ hl X = U) (hV : levelV μ hl X = U)
    {P β ν ε : ℝ} (hβ : 0 ≤ β) (hν : 0 ≤ ν) (hε : 0 < ε) :
    LogTail l (fun t => μ.real {ω | ∃ u ≥ t, ∃ x p : V, ‖x‖ ≤ β*u^ν ∧
      ‖p‖ ≤ P ∧ ε < |X p u x ω - U p|}) := by
  let Q := Metric.closedBall (0 : V) P
  have hc : Continuous (fun p : Q => U p) := by
    rw [← hU]
    exact (h.levels hl).1.comp continuous_subtype_val
  have hup := h.upper_later hl (Q := Q) (isCompact_closedBall _ _)
    (hc.add (continuous_const (y := ε))) (fun p => by rw [hU]; exact lt_add_of_pos_right _ hε)
    hβ hν
  have hlo := h.lower_later hl (Q := Q) (isCompact_closedBall _ _)
    (hc.sub (continuous_const (y := ε))) (fun p => by rw [hV]; exact sub_lt_self _ hε)
    hβ hν
  refine Rapid.mono (Rapid.add (logPower_tendsto hl) hup hlo) (Eventually.of_forall fun t => ?_)
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) (measureReal_union_le _ _)
  rintro ω ⟨u,hu,x,p,hx,hp,hbad⟩
  have hq : p ∈ Q := by simpa [Q,Metric.mem_closedBall] using hp
  rcases lt_abs.mp hbad with h' | h'
  · exact Or.inl ⟨u,hu,x,hx,⟨p,hq⟩,by change U p + ε < X p u x ω; linarith⟩
  · exact Or.inr ⟨u,hu,x,hx,⟨p,hq⟩,by change X p u x ω < U p - ε; linarith⟩

theorem AffineLaw.full_event (h : AffineLaw μ X)
    {U : V → ℝ} (hU : levelU μ one_ne_zero X = U) (hV : levelV μ one_ne_zero X = U) :
    ∀ᵐ ω ∂μ, ∀ P J ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      ∀ x p : V, ‖x‖ ≤ J*t → ‖p‖ ≤ P → |X p t x ω - U p| < ε := by
  refine ae_uniform_affine (X := fun ω t x p => X p t x ω) (U := U) ?_
  intro P J ε _ hJ hε
  simpa only [AffineFailure, Real.rpow_one] using
    h.abs_later (P := P) one_ne_zero hU hV hJ (zero_le_one : (0:ℝ) ≤ 1) hε

end
end FiniteRange.Shared
