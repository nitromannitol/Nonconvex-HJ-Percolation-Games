import FiniteRange.Games.Assembly.LineCorrectionGrowth
import FiniteRange.Games.Assembly.LineLocalConcentration
import FiniteRange.Games.EscapeCover
import FiniteRange.Games.ErgodicAverages

/-! L9. The real tie-payment field and its smoothed maximum are bounded,
stationary, finite-neighborhood functionals. The permitted ergodic
theorem along the nonzero displacement gives the required negative
mean after sufficiently large fixed smoothing length. -/
open Filter Topology MeasureTheory Set
open scoped BigOperators
namespace FiniteRange.Games
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_minTie {A : Type*} [Fintype A] [Nonempty A]
    (q : A→ℤ) (g : Ω→A→ℝ) (hg : ∀ a, Measurable (fun ω => g ω a)) :
    Measurable (fun ω => minTie q (g ω)) := by
  unfold minTie
  letI : Nonempty {a : A // q a=minMove q} := ⟨⟨argmin (fun a => (q a:ℝ)),rfl⟩⟩
  apply measurable_finiteMin
  intro a
  exact hg a.val

theorem measurable_maxTie {A : Type*} [Fintype A] [Nonempty A]
    (q : A→ℤ) (g : Ω→A→ℝ) (hg : ∀ a, Measurable (fun ω => g ω a)) :
    Measurable (fun ω => maxTie q (g ω)) := by
  unfold maxTie
  letI : Nonempty {a : A // q a=maxMove q} := ⟨⟨argmax (fun a => (q a:ℝ)),rfl⟩⟩
  apply measurable_finiteMax
  intro a
  exact hg a.val

variable {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem measurable_fairTie (q : I→J→ℤ) :
    Measurable (fairTie q : (I→J→ℝ)→ℝ) := by
  unfold fairTie maxFirstTie minFirstTie
  apply Measurable.div_const
  apply Measurable.add
  · apply measurable_maxTie
    intro i
    apply measurable_minTie
    intro j
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  · apply measurable_minTie
    intro j
    apply measurable_maxTie
    intro i
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem lineAverage_abs_bound (a : ℤ) (A : ℤ→ℝ) {M : ℝ}
    (hM : 0≤M) (hA : ∀ x, |A x|≤M) (m : ℕ) (z : ℤ) :
    |lineAverage a A m z|≤M := by
  by_cases hm : m=0
  · simp [hm,lineAverage,hM]
  have hm' : 0<(m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  unfold lineAverage
  rw [abs_div,abs_of_pos (by positivity : 0<2*(m:ℝ)),div_le_iff₀ (by positivity : 0<2*(m:ℝ))]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _j∈Finset.range m, (2*M) := Finset.sum_le_sum fun j _ =>
      (abs_add_le _ _).trans (by linarith only [hA (z-((j:ℤ)+1)*a),hA (z+((j:ℤ)+1)*a)])
    _ = _ := by simp; ring

theorem lineExcess_abs_bound (a m : ℕ) (A : ℤ→ℝ) {M : ℝ}
    (hM : 0≤M) (hA : ∀ x, |A x|≤M) (b : ℝ) (right : Bool) (z : ℤ) :
    |lineExcess a m A b right z|≤2*(M+|b|)/(a:ℝ)^2 := by
  unfold lineExcess finiteMax
  let j := argmax fun j : Fin (2*a+1) =>
    let v := lineAverage (a:ℤ) A m (z+(j.val:ℤ)-(a:ℤ))
    if right then 2*(v-b)/(a:ℝ)^2 else 2*(b-v)/(a:ℝ)^2
  have hh := lineAverage_abs_bound (a:ℤ) A hM hA m (z+(j.val:ℤ)-(a:ℤ))
  cases right
  · change |2*(b-lineAverage (a:ℤ) A m (z+(j.val:ℤ)-(a:ℤ)))/(a:ℝ)^2|≤_
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg (a:ℝ))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith only [hh])) (by norm_num)) (sq_nonneg _)
  · change |2*(lineAverage (a:ℤ) A m (z+(j.val:ℤ)-(a:ℤ))-b)/(a:ℝ)^2|≤_
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg (a:ℝ))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (by linarith only [hh])) (by norm_num)) (sq_nonneg _)

omit [MeasurableSpace Ω] in
theorem lineExcess_measurable_local (q : I→J→ℤ) (g : Ω→PayoffField ℤ I J)
    (a m : ℕ) (b : ℝ) (right : Bool) (z : ℤ) :
    Measurable[restrictionSigma g (lineNeighborhood (((m:ℝ)+1)*a) z)]
      (fun ω => lineExcess a m (fun x => fairTie q (g ω x)) b right z) := by
  let S := lineNeighborhood (((m:ℝ)+1)*a) z
  have read (y : ℤ) (hy : y∈S) :
      Measurable[restrictionSigma g S] (fun ω => fairTie q (g ω y)) := by
    apply (measurable_fairTie q).comp
    exact measurable_iff_comap_le.mpr
      (le_iSup (fun x : S => MeasurableSpace.comap (fun ω => g ω x) inferInstance) ⟨y,hy⟩)
  have hloc (j : Fin (2*a+1)) (i : ℕ) (hi : i<m) (sgn : Bool) :
      (if sgn then z+(j.val:ℤ)-(a:ℤ)+((i:ℤ)+1)*(a:ℤ)
        else z+(j.val:ℤ)-(a:ℤ)-((i:ℤ)+1)*(a:ℤ))∈S := by
    have hj : (j.val:ℝ)≤2*(a:ℝ) := by exact_mod_cast (show j.val≤2*a by omega)
    have hi' : (i:ℝ)+1≤m := by exact_mod_cast (show i+1≤m by omega)
    have hja : |(j.val:ℝ)-(a:ℝ)|≤(a:ℝ) := abs_le.mpr
      ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) j.val],by linarith only [hj]⟩
    have hia : |((i:ℝ)+1)*(a:ℝ)|≤(m:ℝ)*a := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg _)
    cases sgn
    · change |((z+(j.val:ℤ)-(a:ℤ)-((i:ℤ)+1)*(a:ℤ)-z:ℤ):ℝ)|≤_
      push_cast
      rw [show (z:ℝ)+(j.val:ℝ)-(a:ℝ)-((i:ℝ)+1)*(a:ℝ)-(z:ℝ)=
        (j.val:ℝ)-(a:ℝ)-((i:ℝ)+1)*(a:ℝ) by ring]
      exact (abs_sub _ _).trans (by linarith only [hja,hia])
    · change |((z+(j.val:ℤ)-(a:ℤ)+((i:ℤ)+1)*(a:ℤ)-z:ℤ):ℝ)|≤_
      push_cast
      rw [show (z:ℝ)+(j.val:ℝ)-(a:ℝ)+((i:ℝ)+1)*(a:ℝ)-(z:ℝ)=
        (j.val:ℝ)-(a:ℝ)+((i:ℝ)+1)*(a:ℝ) by ring]
      exact (abs_add_le _ _).trans (by linarith only [hja,hia])
  letI : MeasurableSpace Ω := restrictionSigma g S
  unfold lineExcess
  apply measurable_finiteMax
  intro j
  have hbar : Measurable[restrictionSigma g S] (fun ω =>
      lineAverage (a:ℤ) (fun x => fairTie q (g ω x)) m (z+(j.val:ℤ)-(a:ℤ))) := by
    unfold lineAverage
    apply Measurable.div_const
    apply Finset.measurable_sum
    intro i hi
    exact (read _ (hloc j i (Finset.mem_range.mp hi) false)).add
      (read _ (hloc j i (Finset.mem_range.mp hi) true))
  cases right
  · exact (measurable_const.mul (measurable_const.sub hbar)).div_const _
  · exact (measurable_const.mul (hbar.sub_const b)).div_const _

theorem stationary_scalar_integral (shift : ℤ→Ω→Ω) (hpres : ∀ k, MeasurePreserving (shift k) μ μ)
    (F : Ω→ℤ→ℝ) (hF : ∀ x, Measurable (fun ω => F ω x))
    (hstat : ∀ᵐ ω ∂μ, ∀ k x, F (shift k ω) x=F ω (x+k)) (x : ℤ) :
    (∫ ω, F ω x ∂μ)=∫ ω, F ω 0 ∂μ := by
  have he : (fun ω => F (shift x ω) 0)=ᵐ[μ](fun ω => F ω x) := by
    filter_upwards [hstat] with ω hw
    simpa only [zero_add] using hw x 0
  calc
    _ = ∫ ω,F (shift x ω) 0 ∂μ := integral_congr_ae he.symm
    _ = ∫ ω,F ω 0 ∂μ := by
      rw [← integral_map (hpres x).measurable.aemeasurable (hF 0).aemeasurable.aestronglyMeasurable,
        (hpres x).map_eq]

variable [IsProbabilityMeasure μ]

theorem lineAverage_ergodic (T : Ω≃ᵐΩ) (hT : Ergodic T μ) (hX6 : X6Pointwise μ)
    (a : ℤ) (A : Ω→ℤ→ℝ) (hI : ∀ x, Integrable (fun ω => A ω x) μ)
    (hstat : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ x,
      A (T^[n] ω) x=A ω (x+(n:ℤ)*a) ∧
        A (T.symm^[n] ω) x=A ω (x-(n:ℤ)*a)) :
    ∀ᵐ ω ∂μ, ∀ x : ℤ, Tendsto (fun m : ℕ => lineAverage a (A ω) m x) atTop
      (𝓝 (∫ ω', A ω' x ∂μ)) := by
  apply ae_all_iff.mpr
  intro x
  have hplus := (hT.toMeasurePreserving.quasiMeasurePreserving.ae
    (ergodic_average_ae hX6 T hT (fun ω => A ω x) (hI x)))
  have hminus := (hT.symm.toMeasurePreserving.quasiMeasurePreserving.ae
    (ergodic_average_ae hX6 T.symm hT.symm (fun ω => A ω x) (hI x)))
  filter_upwards [hplus,hminus,hstat] with ω hp hn hw
  have he (m : ℕ) : lineAverage a (A ω) m x=
      (ergodicAverage T (fun ω => A ω x) m (T ω)+
        ergodicAverage T.symm (fun ω => A ω x) m (T.symm ω))/2 := by
    unfold lineAverage ergodicAverage
    simp_rw [← Function.iterate_succ_apply,fun j : ℕ => (hw (j+1) x).1,
      fun j : ℕ => (hw (j+1) x).2,Nat.cast_succ,Finset.sum_add_distrib]
    by_cases hm : m=0
    · simp [hm]
    have hm' : (m:ℝ)≠0 := by exact_mod_cast hm
    field_simp
    ring
  simp_rw [he]
  simpa using (hp.add hn).div_const 2

theorem lineExcess_tendsto (a : ℕ) (A : ℕ→ℤ→ℝ) (μ₀ b : ℝ) (right : Bool) (z : ℤ)
    (hA : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 μ₀)) :
    Tendsto (fun m => finiteMax (fun j : Fin (2*a+1) =>
      if right then 2*(A m (z+(j.val:ℤ)-(a:ℤ))-b)/(a:ℝ)^2
      else 2*(b-A m (z+(j.val:ℤ)-(a:ℤ)))/(a:ℝ)^2)) atTop
      (𝓝 (if right then 2*(μ₀-b)/(a:ℝ)^2 else 2*(b-μ₀)/(a:ℝ)^2)) := by
  let v := if right then 2*(μ₀-b)/(a:ℝ)^2 else 2*(b-μ₀)/(a:ℝ)^2
  have ht : Tendsto (fun m (j : Fin (2*a+1)) =>
      if right then 2*(A m (z+(j.val:ℤ)-(a:ℤ))-b)/(a:ℝ)^2
      else 2*(b-A m (z+(j.val:ℤ)-(a:ℤ)))/(a:ℝ)^2) atTop (𝓝 (fun _ => v)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    cases right
    · exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub (hA _))).div_const _
    · exact (tendsto_const_nhds.mul ((hA _).sub_const b)).div_const _
  have hc : Continuous (fun f : Fin (2*a+1)→ℝ => finiteMax f) :=
    continuous_finiteMax_functions (fun j (f : Fin (2*a+1)→ℝ) => f j) (fun j => continuous_apply j)
  simpa only [Function.comp_def,finiteMax_const] using (hc.continuousAt.tendsto.comp ht)

end
end FiniteRange.Games
