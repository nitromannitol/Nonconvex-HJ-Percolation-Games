import FiniteRange.Games.IidField
import FiniteRange.Games.Criteria
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! G3: the single common i.i.d. uniform-label sample space realizes
all Bernoulli densities simultaneously as scalar site-vector payments.
Both players' action sets are Bool and their separate signed moves
are the two axis generators. -/

open MeasureTheory ProbabilityTheory Set

namespace FiniteRange.Games

noncomputable section

def unitUniform : Measure ℝ := volume.restrict (Icc 0 1)

instance unitUniform_probability : IsProbabilityMeasure unitUniform := by
  constructor
  simp [unitUniform,Measure.restrict_apply,Real.volume_Icc]

def uniformLabels (X : Type*) : Measure (X → ℝ) := Measure.infinitePi (fun _ : X => unitUniform)

instance uniformLabels_probability (X : Type*) : IsProbabilityMeasure (uniformLabels X) := by
  unfold uniformLabels
  infer_instance

def densityPayment (θ : ℝ) (u : ℝ) : SiteVector Bool Bool :=
  fun _ _ => if u≤θ then 1 else 0

def densityField (θ : ℝ) (ω : Site 2 → ℝ) : PayoffField (Site 2) Bool Bool :=
  fun x => densityPayment θ (ω x)

theorem densityPayment_measurable (θ : ℝ) : Measurable (densityPayment θ) := by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact measurable_const.ite measurableSet_Iic measurable_const

theorem densityField_measurable (θ : ℝ) : Measurable (densityField θ) :=
  measurable_pi_iff.mpr fun x => (densityPayment_measurable θ).comp (measurable_pi_apply x)

theorem densityField_iid (θ : ℝ) : IidSiteVectors (uniformLabels (Site 2)) (densityField θ) := by
  have hi := iIndepFun_infinitePi (P := fun _ : Site 2 => unitUniform) (X := fun _ => id) (fun _ => measurable_id)
  refine ⟨hi.comp (fun _ => densityPayment θ) (fun _ => densityPayment_measurable θ),?_⟩
  intro x y
  have he : IdentDistrib (fun ω : Site 2 → ℝ => ω x) (fun ω => ω y)
      (uniformLabels (Site 2)) (uniformLabels (Site 2)) :=
    ⟨(measurable_pi_apply x).aemeasurable,(measurable_pi_apply y).aemeasurable,
      (Measure.infinitePi_map_eval (fun _ : Site 2 => unitUniform) x).trans
        (Measure.infinitePi_map_eval (fun _ : Site 2 => unitUniform) y).symm⟩
  exact he.comp (densityPayment_measurable θ)

theorem densityField_standing (θ : ℝ) :
    StandingHypotheses (uniformLabels (Site 2)) (densityField θ) 1 := by
  refine ⟨by norm_num,densityField_measurable θ,Filter.Eventually.of_forall ?_,
    iidSite_stationary (densityField θ) (densityField_measurable θ) (densityField_iid θ),?_⟩
  · intro ω x i j
    simp only [densityField,densityPayment]
    split <;> norm_num
  · exact iidSite_finiteRange (densityField θ) (densityField_measurable θ) (densityField_iid θ)
      (fun x y => dist (embed x) (embed y)) (fun x => dist_self _)

/-- Max's vertical and Min's horizontal moves in the benchmark. -/
def verticalStep : Site 2 := fun i => if i=1 then 1 else 0

def horizontalStep : Site 2 := fun i => if i=0 then 1 else 0

def benchmarkMoves : Bool → Bool → Site 2 := separatedMoves verticalStep horizontalStep

theorem benchmark_axes_independent : LinearIndependent ℝ
    (fun i : Fin 2 => if i=0 then embed verticalStep else embed horizontalStep) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrArg (fun x : Space 2 => x 0) hg
  have h1 := congrArg (fun x : Space 2 => x 1) hg
  fin_cases i
  · simpa [Fin.sum_univ_two,verticalStep,horizontalStep,embed] using h1
  · simpa [Fin.sum_univ_two,verticalStep,horizontalStep,embed] using h0

theorem densityField_mono (ω : Site 2 → ℝ) {θ θ' : ℝ} (h : θ≤θ') (x : Site 2) (i j : Bool) :
    densityField θ ω x i j≤densityField θ' ω x i j := by
  change (if ω x≤θ then (1:ℝ) else 0) ≤ if ω x≤θ' then 1 else 0
  by_cases hx : ω x≤θ
  · rw [if_pos hx,if_pos (hx.trans h)]
  · rw [if_neg hx]
    split <;> norm_num

end
end FiniteRange.Games
