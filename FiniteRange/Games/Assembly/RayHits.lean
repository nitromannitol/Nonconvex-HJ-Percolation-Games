import FiniteRange.Games.Assembly.Trials

/-! H4. For a ray endpoint in the real span it suffices to test the
sites within half the low-ball radius. If this set is nonempty, every
one of its sites is a possible center of the larger lattice ball. -/
open MeasureTheory Set
namespace FiniteRange.Games.TranslateModel
noncomputable section
variable {X I J Ω E : Type*} [AddCommGroup X] [MetricSpace X] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (m : TranslateModel X I J μ d)
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [MetricSpace E]

def spanHit (ι : X → E) (p : X →+ ℝ) (n : ℕ) (r : ℝ) (B : Set ℝ) (z : E) : Set Ω :=
  {ω | ∃ x, dist (ι x) z ≤ r ∧ m.mean p n x ω ∈ B}

theorem spanHit_subset {ι : X → E} (hi : Isometry ι) (r : ℝ) (z : E) :
    ∃ x : X, ∀ y, dist (ι y) z ≤ r → dist y x ≤ 2*r := by
  by_cases h : ∃ x, dist (ι x) z ≤ r
  · obtain ⟨x,hx⟩ := h
    refine ⟨x,fun y hy => ?_⟩
    rw [← hi.dist_eq]
    linarith [dist_triangle_right (ι y) (ι x) z]
  push Not at h
  exact ⟨0,fun y hy => (not_lt.mpr hy (h y)).elim⟩

omit [IsProbabilityMeasure μ] in
theorem spanHit_local {ι : X → E} (hi : Isometry ι) (p : X →+ ℝ) (n : ℕ)
    (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (z : E) :
    MeasurableSet[restrictionSigma m.g {x | dist (ι x) z ≤ r+m.D*n}]
      (m.spanHit ι p n r B z) := by
  obtain ⟨x,hx⟩ := spanHit_subset hi r z
  have hf : {y | dist (ι y) z ≤ r}.Finite := (m.finite x (2*r)).subset (fun y => hx y)
  let S := {y | dist (ι y) z ≤ r+m.D*n}
  have hloc (y) (hy : dist (ι y) z ≤ r) :
      MeasurableSet[restrictionSigma m.g S] {ω | m.mean p n y ω ∈ B} := by
    apply m.mean_restrict p n y S _ hB
    intro w hw
    change dist (ι w) z ≤ _
    exact (dist_triangle (ι w) (ι y) z).trans (by rw [hi.dist_eq]; linarith)
  have hu := hf.measurableSet_biUnion
    (f := fun y => {ω | m.mean p n y ω ∈ B}) (fun y hy => hloc y hy)
  convert hu using 1
  ext ω
  simp [spanHit]

theorem spanHit_bound {ι : X → E} (hi : Isometry ι) (p : X →+ ℝ) (n : ℕ)
    (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (z : E) :
    μ.real (m.spanHit ι p n r B z) ≤ μ.real (m.hit p n (2*r) B 0) := by
  obtain ⟨x,hx⟩ := spanHit_subset hi r z
  rw [← m.hit_law p n (2*r) hB x]
  exact measureReal_mono (fun _ ⟨y,hy,hb⟩ => ⟨y,hx y hy,hb⟩) (measure_ne_top μ _)

theorem separated_hits {ι : X → E} (hi : Isometry ι) (p : X →+ ℝ) (n : ℕ)
    (r : ℝ) {B : Set ℝ} (hB : MeasurableSet B) {K : ℕ} (z : ℕ → E)
    {R : ℝ} (hR : m.ρ < R)
    (hsep : ∀ i j, i < j → j < K → R+2*(r+m.D*n) ≤ dist (z i) (z j))
    {w : ℝ} (hw : μ.real (m.hit p n (2*r) B 0) ≤ w) :
    μ.real {ω | ∀ i < K, ω ∈ m.spanHit ι p n r B (z i)} ≤ w^K := by
  refine m.trials (fun i => m.spanHit ι p n r B (z i))
    (fun i => {x | dist (ι x) (z i) ≤ r+m.D*n}) (measureReal_nonneg.trans hw) hR
    (fun i _ => m.spanHit_local hi p n r hB (z i))
    (fun i _ => (m.spanHit_bound hi p n r hB (z i)).trans hw) ?_
  intro i j hij hj x hx y hy
  change dist (ι x) (z i) ≤ _ at hx
  change dist (ι y) (z j) ≤ _ at hy
  rw [← hi.dist_eq]
  linarith [hsep i j hij hj,dist_triangle (z i) (ι x) (z j),
    dist_triangle (ι x) (ι y) (z j),dist_comm (z i) (ι x)]

end
end FiniteRange.Games.TranslateModel
