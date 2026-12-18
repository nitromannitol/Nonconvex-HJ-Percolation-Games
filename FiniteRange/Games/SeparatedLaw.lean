import FiniteRange.Games.RandomField
import Mathlib.Probability.Moments.SubGaussian

/-! S3/O1: uniform spatial separation gives joint independence of entire
site vectors. Apply the scalar Hoeffding lemma to centered measurable
functions of these vectors. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem separated_site_independent (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r : ℝ} (hr : ρ < r)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (site : A → X) (hsep : ∀ i j, i ≠ j → r ≤ distFn (site i) (site j)) :
    iIndepFun (fun i ω => g ω (site i)) μ := by
  classical
  apply (iIndepFun_iff (fun _ => inferInstance) _ _).mpr
  intro s E hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let S : Set X := {site i}
    let T : Set X := site '' (s : Set A)
    have hsep' : SeparatedBy distFn ρ S T := by
      refine ⟨r,hr,?_⟩
      rintro x hx y ⟨j,hj,rfl⟩
      have hx' : x=site i := hx
      rw [hx']
      exact hsep i j (fun h => hi (h ▸ hj))
    have hleft : MeasurableSet[restrictionSigma g S] (E i) :=
      (le_iSup (fun x : S => MeasurableSpace.comap (fun ω => g ω x) inferInstance)
        ⟨site i,rfl⟩) _ (hE i (Finset.mem_insert_self _ _))
    have hright : MeasurableSet[restrictionSigma g T] (⋂ j ∈ s, E j) := by
      apply Finset.measurableSet_biInter
      intro j hj
      exact (le_iSup (fun x : T => MeasurableSpace.comap (fun ω => g ω x) inferInstance)
        ⟨site j,⟨j,hj,rfl⟩⟩) _ (hE j (Finset.mem_insert_of_mem hj))
    have hind := (indep_iff_forall_indepSet μ).mp (hdep S T hsep') _ _ hleft hright
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,hind.measure_inter_eq_mul,
      ih (fun j hj => hE j (Finset.mem_insert_of_mem hj))]

/-- The centered site entry on any separated family has a sub-Gaussian sum
with parameter proportional to its number of sites, by actual joint
independence from the finite-range hypothesis. -/
theorem separated_sum_subGaussian (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r : ℝ} (hr : ρ < r)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (site : A → X) (hsep : ∀ i j, i ≠ j → r ≤ distFn (site i) (site j))
    (f : SiteVector I J → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ∀ᵐ ω ∂μ, f (g ω x) ∈ Set.Icc (-M) M)
    (s : Finset A) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, (f (g ω (site i)) -
      ∫ ω', f (g ω' (site i)) ∂μ)) ((s.card:ℝ≥0)*((‖M-(-M)‖₊/2)^2)) μ := by
  let F := fun i ω => f (g ω (site i))
  have hi := (separated_site_independent g distFn hr hdep site hsep).comp (fun _ => f) (fun _ => hf)
  have hj := hi.comp (fun i x => x-∫ ω', F i ω' ∂μ) (fun _ => measurable_id.sub_const _)
  have hsub (i : A) : HasSubgaussianMGF (fun ω => F i ω-∫ ω', F i ω' ∂μ)
      ((‖M-(-M)‖₊/2)^2) μ :=
    hasSubgaussianMGF_of_mem_Icc (hf.comp ((measurable_pi_apply (site i)).comp hg)).aemeasurable (hM _)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hj (s := s) (fun i _ => hsub i)
  simpa only [Finset.sum_const,nsmul_eq_mul,Function.comp_apply,F] using h

end
end FiniteRange.Games
