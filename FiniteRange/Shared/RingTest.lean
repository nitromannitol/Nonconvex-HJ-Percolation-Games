import FiniteRange.Shared.RingMesh
import FiniteRange.Shared.Amplify
import FiniteRange.HJ.RandomField

/-! The fixed-radius finite tests in HJ G4. A comparison on the mesh is
made at an intermediate level so that every point of the annulus is covered. -/
open Filter Set MeasureTheory ProbabilityTheory Real Metric
namespace FiniteRange.Shared
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d k : ℕ} {X : Observation d Ω} {a b α J ε R : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem LogTail.add_all {f g : ℝ → ℝ} (hf : LogTail k f) (hg : LogTail k g) :
    LogTail k (fun t => f t + g t) := by
  by_cases hk : k = 0
  · subst k
    intro A hA
    filter_upwards [hf (A+1) (by linarith),hg (A+1) (by linarith)] with t ht hu
    simp only [pow_zero,mul_one] at *
    have he := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (-(A+1))).le
    rw [← exp_add,show 1 + -(A+1) = -A by ring] at he
    linarith
  exact Rapid.add (logPower_tendsto hk) hf hg

theorem LogTail.sum_all {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, LogTail k (f i)) : LogTail k (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show LogTail k (fun _ => 0) from
      fun _ _ => Eventually.of_forall fun _ => (exp_pos _).le)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add_all (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def meshFailure (X : Observation d Ω) (α a : ℝ) (s : Finset (V × V)) (y : V) (R : ℝ) :=
  ⋃ i ∈ s, {ω | a < X i.1 (α*‖R • i.2‖) (y+R • i.2) ω}

omit [IsProbabilityMeasure μ] in
theorem mesh_probability (h : AffineLaw μ X) (hα : 0 < α) (hJ : 0 < J)
    {s : Finset (V × V)} (hz : ∀ i ∈ s, i.2 ∈ shell d J)
    (hq : ∀ i ∈ s, LogTail k (fun t => μ.real {ω | a < X i.1 t 0 ω})) :
    ∃ f, LogTail k f ∧ ∀ R > 0, ∀ y, μ.real (meshFailure X α a s y R) ≤ f R := by
  let g := fun (i : V × V) (R : ℝ) => μ.real {ω | a < X i.1 (α*‖i.2‖*R) 0 ω}
  have ht (i : V × V) (hi : i ∈ s) : 0 < α * ‖i.2‖ :=
    mul_pos hα ((div_pos one_pos hJ).trans_le (hz i hi).1)
  refine ⟨fun R => ∑ i ∈ s, g i R,LogTail.sum_all s g ?_,?_⟩
  · intro i hi
    simpa only [g,Real.rpow_one] using (hq i hi).rescale (ht i hi) one_pos
  intro R hR y
  refine (measureReal_biUnion_finset_le s _).trans (Finset.sum_le_sum ?_)
  intro i hi
  unfold g
  rw [norm_smul,Real.norm_of_nonneg hR.le,show α * (R * ‖i.2‖) = α * ‖i.2‖ * R by ring]
  exact le_of_eq (congrArg ENNReal.toReal (h.stationary i.1 _ (mul_pos (ht i hi) hR)
    (y + R • i.2) (Ioi a) measurableSet_Ioi))

omit [IsProbabilityMeasure μ] in
theorem test_mesh (h : AffineLaw μ X) (hα : 0 < α) (hJ : 0 < J) (hab : a < b)
    {P : ℝ} (hP : 1 ≤ P) (Q : Finset V) (hq : ∀ q ∈ Q, ‖q‖ ≤ P)
    (ht : ∀ q ∈ Q, LogTail k (fun t => μ.real {ω | a < X q t 0 ω})) :
    ∃ s : Finset (V × V), (∀ i ∈ s, i.1 ∈ Q ∧ i.2 ∈ shell d J) ∧
      (∃ f, LogTail k f ∧ ∀ R > 0, ∀ y, μ.real (meshFailure X α a s y R) ≤ f R) ∧
      ∀ᶠ R in atTop, ∀ x y : V, dist x y ≤ 1 → ∀ ω ∉ meshFailure X α a s y R,
        ∀ q ∈ Q, ∀ z : V, R/J ≤ ‖z‖ → ‖z‖ ≤ J*R → X q (α*‖z‖) (x+z) ω ≤ b := by
  classical
  obtain ⟨C,_,hC,_,hm,_⟩ := h.moduli P hP
  obtain ⟨e,he,he',he''⟩ := mesh_exists hα hJ hC hab
  obtain ⟨S,hS,hfin,hcov⟩ := finite_cover_balls_of_compact (compact_shell d J) he
  let s := Q ×ˢ hfin.toFinset
  have hs : ∀ i ∈ s, i.1 ∈ Q ∧ i.2 ∈ shell d J := by
    intro i hi
    obtain ⟨hq',hz⟩ := Finset.mem_product.mp hi
    exact ⟨hq',hS (hfin.mem_toFinset.mp hz)⟩
  refine ⟨s,hs,mesh_probability h hα hJ (fun i hi => (hs i hi).2)
    (fun i hi => ht _ (hs i hi).1),?_⟩
  filter_upwards [eventually_ge_atTop (1/e)] with R hR x y hxy ω hω q hq' z hz hz'
  have hr := (div_pos one_pos he).trans_le hR
  have hu : R⁻¹ • z ∈ shell d J := by
    unfold shell
    rw [mem_setOf_eq,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hr).mpr (by rwa [show 1/J*R = R/J by ring]),(div_le_iff₀ hr).mpr hz'⟩
  obtain ⟨w,hw,hd⟩ := mem_iUnion₂.mp (hcov hu)
  have hqw : (q,w) ∈ s := Finset.mem_product.mpr ⟨hq',hfin.mem_toFinset.mpr hw⟩
  have hh : X q (α * ‖R • w‖) (y + R • w) ω ≤ a :=
    le_of_not_gt fun hh => hω (mem_iUnion₂.mpr ⟨(q,w),hqw,hh⟩)
  have hcomp := mesh_compare hα hJ hC he he' he'' hR hab (fun t x => X q t x ω)
    (fun t ht u hu x y => hm q (hq q hq') t ht u hu x y ω)
    hxy hu (hS hw) (mem_ball.mp hd).le
  rw [smul_inv_smul₀ hr.ne'] at hcomp
  linarith [(abs_le.mp hcomp).2]

end FiniteRange.Shared
