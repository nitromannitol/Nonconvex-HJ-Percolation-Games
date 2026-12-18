import FiniteRange.Games.SeparatedLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! S3: partition retained departures into finitely many separated
classes. Each class uses the actual independent-site moment estimate.
A union over classes gives exponential bounds with modified constants,
sufficient for the all-word estimate. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Chernoff estimate at an arbitrary positive parameter rather than
optimizing it, useful for the subsequent sum over deterministic words. -/
theorem subGaussian_absolute_tail {Y : Ω → ℝ} {v : ℝ≥0} (hY : HasSubgaussianMGF Y v μ)
    {t s : ℝ} (ht : 0≤t) :
    μ.real {ω | s < |Y ω|} ≤ 2*Real.exp (-t*s+(v:ℝ)*t^2/2) := by
  have hpos := measure_ge_le_exp_mul_mgf (X := Y) (μ := μ) s ht (hY.integrable_exp_mul t)
  have hneg := measure_ge_le_exp_mul_mgf (X := -Y) (μ := μ) s ht (hY.neg.integrable_exp_mul t)
  have hp : μ.real {ω | s≤Y ω} ≤ Real.exp (-t*s+(v:ℝ)*t^2/2) := by
    exact hpos.trans (by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (hY.mgf_le t) (Real.exp_pos _).le)
  have hn : μ.real {ω | s≤ -Y ω} ≤ Real.exp (-t*s+(v:ℝ)*t^2/2) := by
    apply hneg.trans
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hY.neg.mgf_le t) (Real.exp_pos _).le
  have hsubset : {ω | s< |Y ω|} ⊆ {ω | s≤Y ω} ∪ {ω | s≤ -Y ω} := by
    intro ω hω
    change s< |Y ω| at hω
    rw [abs_eq_max_neg,max_def] at hω
    split at hω
    · exact Or.inr hω.le
    · exact Or.inl hω.le
  exact (measureReal_mono hsubset (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (by linarith))

variable {X I J : Type*} [DecidableEq X]

/-- A finite sum partitioned into K classes of mutually separated sites.
The parameter multiplying the squared exponential argument is bounded by
the total number of sites. No independence between classes is required. -/
theorem colored_site_sum_tail (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r : ℝ} (hr : ρ<r)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (S : Finset X) {K : ℕ} (hK : 0<K) (color : X → Fin K)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x≠y → color x=color y → r≤distFn x y)
    (f : SiteVector I J → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ∀ᵐ ω ∂μ, f (g ω x) ∈ Set.Icc (-M) M)
    {t s : ℝ} (ht : 0≤t) :
    μ.real {ω | s< |∑ x ∈ S, (f (g ω x)-∫ ω', f (g ω' x) ∂μ)|} ≤
      2*(K:ℝ)*Real.exp (-t*(s/K)+((S.card:ℝ)*((‖M-(-M)‖₊/2)^2:ℝ≥0))*t^2/2) := by
  classical
  let A := fun x ω => f (g ω x)-∫ ω', f (g ω' x) ∂μ
  let T := fun i : Fin K => S.filter (fun x => color x=i)
  let F := fun i => {ω | s/K< |∑ x ∈ T i, A x ω|}
  let v := ((‖M-(-M)‖₊/2)^2 : ℝ≥0)
  have hclass (i : Fin K) :
      μ.real (F i) ≤ 2*Real.exp (-t*(s/K)+(S.card:ℝ)*v*t^2/2) := by
    have hs : ∀ x y : ↥(T i), x≠y → r≤distFn x y := by
      intro x y hxy
      obtain ⟨hx,hcx⟩ := Finset.mem_filter.mp x.property
      obtain ⟨hy,hcy⟩ := Finset.mem_filter.mp y.property
      exact hsep x hx y hy (fun he => hxy (Subtype.ext he)) (hcx.trans hcy.symm)
    have hsub := separated_sum_subGaussian g distFn hr hdep
      (fun x : ↥(T i) => x.val) hs f hf hg M hM Finset.univ
    have hsub' : HasSubgaussianMGF (fun ω => ∑ x ∈ T i, A x ω)
        ((T i).card * v) μ := by
      have he : (fun ω => ∑ x : ↥(T i), (f (g ω x)-∫ ω', f (g ω' x) ∂μ)) =
          (fun ω => ∑ x ∈ T i, A x ω) := by
        funext ω
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (T i) (fun x => A x ω)
      rw [← he]
      simpa only [Finset.card_univ,Fintype.card_coe,v] using hsub
    have h := subGaussian_absolute_tail (s := s/K) hsub' ht
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hh : ((T i).card:ℝ)≤S.card := by exact_mod_cast Finset.card_filter_le _ _
    push_cast
    gcongr
  have hsubset : {ω | s< |∑ x ∈ S, A x ω|} ⊆ ⋃ i, F i := by
    intro ω hω
    by_contra! hno
    have hno' : ∀ i : Fin K, |∑ x ∈ T i, A x ω| ≤ s/K := by
      intro i
      apply le_of_not_gt
      intro hi
      exact hno (Set.mem_iUnion.mpr ⟨i,hi⟩)
    have he : ∑ x ∈ S, A x ω = ∑ i : Fin K, ∑ x ∈ T i, A x ω := by
      symm
      exact Finset.sum_fiberwise S color (fun x => A x ω)
    have hk' : 0<(K:ℝ) := by exact_mod_cast hK
    have hp : |∑ i : Fin K, ∑ x ∈ T i, A x ω| ≤ s := by
      calc
        _ ≤ ∑ i : Fin K, |∑ x ∈ T i, A x ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin K, s/K := Finset.sum_le_sum (fun i _ => hno' i)
        _ = s := by simp; field_simp
    change s< |∑ x ∈ S,A x ω| at hω
    rw [he] at hω
    exact (not_lt_of_ge hp) hω
  calc
    _ ≤ μ.real (⋃ i, F i) := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ i, μ.real (F i) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ i : Fin K, 2*Real.exp (-t*(s/K)+(S.card:ℝ)*v*t^2/2) :=
      Finset.sum_le_sum (fun i _ => hclass i)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [v]; ring

end
end FiniteRange.Games
