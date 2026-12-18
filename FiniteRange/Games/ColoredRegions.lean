import FiniteRange.Games.ColoredConcentration
import FiniteRange.Games.SeparatedRegions

/-! O2: the centered sums of bounded local block values concentrate
when their support regions admit a finite coloring of separated
classes. Arbitrary dependence is allowed inside each support region. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem colored_region_sum_tail (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r : ℝ} (hr : ρ<r)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (S : Finset A) {K : ℕ} (hK : 0<K) (color : A → Fin K)
    (regions : A → Set X)
    (hsep : ∀ i∈S, ∀ j∈S, i≠j → color i=color j →
      ∀ x∈regions i, ∀ y∈regions j, r≤distFn x y)
    (F : A → Ω → ℝ) (hF : ∀ i, Measurable[restrictionSigma g (regions i)] (F i))
    (hm : ∀ i, Measurable (F i)) (M : ℝ)
    (hM : ∀ i, ∀ᵐ ω ∂μ, F i ω∈Set.Icc (-M) M)
    {t s : ℝ} (ht : 0≤t) :
    μ.real {ω | s< |∑ i∈S, (F i ω-∫ ω', F i ω' ∂μ)|}≤
      2*(K:ℝ)*Real.exp (-t*(s/K)+(S.card:ℝ)*((‖M-(-M)‖₊/2)^2:ℝ≥0)*t^2/2) := by
  classical
  let Y := fun i ω => F i ω-∫ ω', F i ω' ∂μ
  let T := fun k : Fin K => S.filter (fun i => color i=k)
  let E := fun k => {ω | s/K< |∑ i∈T k, Y i ω|}
  let v := ((‖M-(-M)‖₊/2)^2 : ℝ≥0)
  have hclass (k : Fin K) : μ.real (E k)≤2*Real.exp (-t*(s/K)+(S.card:ℝ)*v*t^2/2) := by
    have hregions : ∀ i j : ↥(T k), i≠j → ∀ x∈regions i, ∀ y∈regions j, r≤distFn x y := by
      intro i j hij
      obtain ⟨hi,hci⟩ := Finset.mem_filter.mp i.property
      obtain ⟨hj,hcj⟩ := Finset.mem_filter.mp j.property
      exact hsep i hi j hj (fun h => hij (Subtype.ext h)) (hci.trans hcj.symm)
    have hind := separated_regions_independent g distFn hr hdep (fun i : ↥(T k) => regions i) hregions
    have hi : iIndepFun (fun i : ↥(T k) => F i) μ := by
      apply (iIndepFun_iff_iIndep _ _ _).mpr
      exact iIndep_of_iIndep_of_le hind (fun i => (hF i).comap_le)
    have hj := hi.comp (fun i z => z-∫ ω', F i ω' ∂μ) (fun _ => measurable_id.sub_const _)
    have hsub (i : ↥(T k)) : HasSubgaussianMGF (Y i) v μ :=
      hasSubgaussianMGF_of_mem_Icc (hm i).aemeasurable (hM i)
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hj (s := Finset.univ) (fun i _ => hsub i)
    have hsub' : HasSubgaussianMGF (fun ω => ∑ i ∈ T k, Y i ω) ((T k).card*v) μ := by
      have he : (fun ω => ∑ i : ↥(T k), Y i ω)=(fun ω => ∑ i∈T k, Y i ω) := by
        funext ω
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (T k) (fun i => Y i ω)
      rw [← he]
      simpa only [Finset.sum_const,nsmul_eq_mul,Function.comp_apply,Finset.card_univ,Fintype.card_coe] using hsum
    apply (subGaussian_absolute_tail (s := s/K) hsub' ht).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hh : ((T k).card:ℝ)≤S.card := by exact_mod_cast Finset.card_filter_le _ _
    push_cast
    gcongr
  have hsubset : {ω | s< |∑ i∈S,Y i ω|}⊆⋃ k,E k := by
    intro ω hω
    by_contra! hn
    have hno (k : Fin K) : |∑ i∈T k,Y i ω|≤s/K := le_of_not_gt fun h => hn (Set.mem_iUnion.mpr ⟨k,h⟩)
    have he : ∑ i∈S,Y i ω=∑ k : Fin K,∑ i∈T k,Y i ω :=
      (Finset.sum_fiberwise S color (fun i => Y i ω)).symm
    have hp : |∑ k : Fin K,∑ i∈T k,Y i ω|≤s := by
      calc
        _ ≤ ∑ k : Fin K, |∑ i∈T k,Y i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin K, s/K := Finset.sum_le_sum (fun k _ => hno k)
        _ = s := by
          have hK' : 0<(K:ℝ) := by exact_mod_cast hK
          simp; field_simp
    change s< |∑ i∈S,Y i ω| at hω
    rw [he] at hω
    exact (not_lt_of_ge hp) hω
  calc
    _ ≤ μ.real (⋃ k,E k) := measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ k, μ.real (E k) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _k : Fin K, 2*Real.exp (-t*(s/K)+(S.card:ℝ)*v*t^2/2) :=
      Finset.sum_le_sum (fun k _ => hclass k)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [v]; ring

end
end FiniteRange.Games
