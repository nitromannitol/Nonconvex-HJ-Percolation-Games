import FiniteRange.Games.Assembly.SpatialLaw
import FiniteRange.Games.Assembly.TailEvent

/-! H1(i) at one tilt. The simultaneous version over bounded sets
of tilts implies each of these tests by restriction. -/
open MeasureTheory Filter Set
namespace FiniteRange.Games.TranslateModel
open FiniteRange.Shared
noncomputable section
variable {X I J Ω : Type*} [AddCommGroup X] [MetricSpace X]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
  (m : TranslateModel X I J μ d) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def Spatial (p : X →+ ℝ) (K : Set X) (R : Rate (atTop : Filter ℕ)) :=
  ∀ A : ℝ, 1 < A → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    R.small (fun n => μ.real (m.spatialFailure p K C ε A n 0))

omit [IsProbabilityMeasure μ] in
theorem spatial_comparison {p : X →+ ℝ} {K : Set X} {C ε A : ℝ} {n t : ℕ}
    {x y z : X} {ω : Ω} (h : ω ∉ m.spatialFailure p K C ε A n z)
    (hx : dist x z ≤ A*n) (hy : dist y z ≤ A*n) (hxy : y-x ∈ K)
    (ht : n/A ≤ t) (ht' : (t:ℝ) ≤ A*n) :
    m.mean p t x ω ≤ m.mean p t y ω + ε + C*dist x y/t := by
  by_contra! hbad
  apply h
  refine ⟨x-z,?_,y-z,?_,t,?_,ht,ht',?_⟩
  · rwa [← m.shift (x-z) 0 z,sub_add_cancel,zero_add]
  · rwa [← m.shift (y-z) 0 z,sub_add_cancel,zero_add]
  · rwa [sub_sub_sub_cancel_right]
  · rwa [← m.shift (x-z) (y-z) z,sub_add_cancel,sub_add_cancel]

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

def positiveSteps (pos : X →+ E) (b : Module.Basis ι ℝ E) : Set X :=
  {x | ∀ i, 0 ≤ b.coord i (pos x)}

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem spatial_close (pos : X →+ E) (b : Module.Basis ι ℝ E)
    {R : Rate (atTop : Filter ℕ)} {p : X →+ ℝ} (h : m.Spatial p (positiveSteps pos b) R) :
    m.OrderedClose pos b p R := by
  intro ε he
  obtain ⟨C,hC,hf⟩ := h 2 one_lt_two (ε/2) (half_pos he)
  let δ := min 1 (ε/2/(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hb : C*δ ≤ ε/2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < C+1)).mp (show δ ≤ ε/2/(C+1) from min_le_right _ _)
    linarith only [hh,hd]
  have hh : ∀ᶠ z in R.good μ, z.2 ∉ m.spatialFailure p (positiveSteps pos b) C (ε/2) 2 z.1 0 := by
    rw [R.eventually_pair μ]
    simp only [not_not]
    exact hf
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [hh,rate_pos R μ] with z hz hn x y hx hy hxy horder
  have hn' : 0 < (z.1:ℝ) := by positivity
  have hh' := m.spatial_comparison (t:=z.1) hz hx hy
    (by simpa only [positiveSteps,mem_setOf_eq,map_sub] using horder)
    (by linarith only [hn']) (by linarith only [hn'])
  have hc : C*dist x y/z.1 ≤ ε/2 := by
    rw [div_le_iff₀ hn']
    exact (mul_le_mul_of_nonneg_left hxy hC).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb hn'.le)
  linarith only [hh',hc]

end
end FiniteRange.Games.TranslateModel
