import FiniteRange.Games.MoveLattice
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Dynamics.Ergodic.Ergodic

/-! L1/O2: finite-range stationary canonical field laws are ergodic for
all nonzero integer translation shifts. The proof approximates an
invariant event by a finite cylinder and separates its translated copy. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped symmDiff ENNReal

namespace FiniteRange.Games

noncomputable section

variable {d : ℕ} {I J : Type*}

/-- Two finite sets of lattice sites are eventually separated when one is
translated by integer multiples of any nonzero lattice vector. -/
theorem finite_sites_shift_separated (z : Site d) (hz : z≠0)
    (S T : Finset (Site d)) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x∈S, ∀ y∈T, r≤dist (embed x) (embed (y+n • z)) := by
  have hz' : 0<‖embed z‖ := norm_pos_iff.mpr fun h => hz (embed_injective (h.trans embed_zero.symm))
  rw [eventually_all_finset]
  intro x hx
  rw [eventually_all_finset]
  intro y hy
  have hlim : Tendsto (fun n : ℕ => (n:ℝ)*‖embed z‖) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hz').mpr tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.mp hlim) (r+‖embed x-embed y‖)] with n hn
  have he : embed (n • z) = n • embed z := (siteEmbedHom d).map_nsmul n z
  rw [embed_add,he,dist_eq_norm]
  have ht := norm_add_le (embed x-(embed y+n • embed z)) (-(embed x-embed y))
  have hcalc : embed x-(embed y+n • embed z)+ -(embed x-embed y) = -(n • embed z) := by abel
  rw [hcalc,norm_neg,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),norm_neg] at ht
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  linarith

def translateSiteField (z : Site d) (g : PayoffField (Site d) I J) : PayoffField (Site d) I J :=
  fun x => g (x+z)

theorem translateSiteField_measurable (z : Site d) :
    Measurable (translateSiteField (I := I) (J := J) z) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x+z)

theorem translateSiteField_iterate (z : Site d) (n : ℕ) (g : PayoffField (Site d) I J) :
    (translateSiteField z)^[n] g=translateSiteField (n • z) g := by
  induction n with
  | zero => funext x; simp [translateSiteField]
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    funext x
    simp only [translateSiteField,succ_nsmul]
    congr 1
    abel

variable {μ : Measure (PayoffField (Site d) I J)} [IsProbabilityMeasure μ]

/-- Pull back a finite cylinder by a lattice translation. Its support is
precisely the translated finite index set (as a sufficient support). -/
theorem cylinder_translate_local (S : Finset (Site d)) (B : Set (S → SiteVector I J))
    (hB : MeasurableSet B) (z : Site d) :
    MeasurableSet[restrictionSigma (id : PayoffField (Site d) I J → _) ((fun x => x+z) '' (S:Set (Site d)))]
      (translateSiteField z ⁻¹' cylinder S B) := by
  change MeasurableSet[restrictionSigma id ((fun x => x+z) '' (S:Set (Site d)))]
    ((fun g (x : S) => g (x+z)) ⁻¹' B)
  refine (show Measurable[restrictionSigma id ((fun x => x+z) '' (S:Set (Site d)))]
      (fun g (x : S) => g (x+z)) from ?_) hB
  apply (@measurable_pi_iff _ _ _ (restrictionSigma id ((fun x => x+z) '' (S:Set (Site d)))) _ _).mpr
  intro x
  exact measurable_iff_comap_le.mpr (le_iSup (fun t : ((fun x => x+z) '' (S:Set (Site d))) =>
    MeasurableSpace.comap (fun g : PayoffField (Site d) I J => g t) inferInstance)
    ⟨x+z,⟨x,x.property,rfl⟩⟩)

/-- A finite-range stationary canonical field has an ergodic translation
by every nonzero displacement. This uses only the actual sigma-field
independence of the field law and elementary approximations of events. -/
theorem finiteRange_shift_ergodic (z : Site d) (hz : z≠0)
    (hstat : MeasurePreserving (translateSiteField (I := I) (J := J) z) μ μ)
    (hdep : FiniteRangeDependence (fun x y => dist (embed x) (embed y)) μ id) :
    Ergodic (translateSiteField z) μ := by
  classical
  refine ⟨hstat,⟨?_⟩⟩
  intro E hE hinv
  let C := measurableCylinders (fun _ : Site d => SiteVector I J)
  have hC : IsSetRing C := by
    refine ⟨empty_mem_measurableCylinders _,?_,?_⟩
    · intro s t hs ht; exact union_mem_measurableCylinders hs ht
    · intro s t hs ht; exact sdiff_mem_measurableCylinders hs ht
  have hcover : ∃ D : Set (Set (PayoffField (Site d) I J)), D.Countable∧D⊆C∧μ (⋃₀ D)ᶜ=0 := by
    refine ⟨{univ},by simp,?_ ,by simp⟩
    simpa only [singleton_subset_iff] using univ_mem_measurableCylinders (fun _ : Site d => SiteVector I J)
  obtain ⟨ρ,hρ,hdep⟩ := hdep
  let p := μ.real E
  have hp₀ : 0≤p := measureReal_nonneg
  have hp₁ : p≤1 := by dsimp [p]; exact measureReal_le_one
  have hnear (ε : ℝ) (hε : 0<ε) : |p-p*p|≤4*ε := by
    obtain ⟨F,hF,hclose⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := μ) hC hcover generateFrom_measurableCylinders.symm hE (ENNReal.ofReal_pos.mpr hε)
    have hFm : MeasurableSet F := MeasurableSet.of_mem_measurableCylinders hF
    have hclose' : μ.real (F ∆ E)<ε := by
      rw [measureReal_def,← ENNReal.toReal_ofReal hε.le]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hclose
    obtain ⟨S,B,hB,rfl⟩ := (mem_measurableCylinders F).mp hF
    let F : Set (PayoffField (Site d) I J) := cylinder S B
    obtain ⟨n,hn⟩ := (finite_sites_shift_separated z hz S S (ρ+1)).exists
    let V := (translateSiteField (I := I) (J := J) z)^[n]
    let F' := V ⁻¹' F
    have hV : MeasurePreserving V μ μ := hstat.iterate n
    have hInv : V ⁻¹' E=E := by
      exact Function.IsFixedPt.preimage_iterate hinv n
    have hF'm : MeasurableSet F' := hV.measurable hFm
    have hFF' : μ.real (F∩F')=μ.real F*μ.real F := by
      have hsep : SeparatedBy (fun x y => dist (embed x) (embed y)) ρ
          (S:Set (Site d)) ((fun x => x+n • z) '' (S:Set (Site d))) := by
        refine ⟨ρ+1,by linarith,?_⟩
        rintro x hx _ ⟨y,hy,rfl⟩
        exact hn x hx y hy
      have h := hdep _ _ hsep
      have hF₁ := cylinder_translate_local S B hB (0:Site d)
      have hzero : (fun x : Site d => x+0) '' (S:Set (Site d))=(S:Set (Site d)) := by simp
      rw [hzero] at hF₁
      have hz0 : translateSiteField (I := I) (J := J) (0:Site d)=id := by funext g x; simp [translateSiteField]
      rw [hz0] at hF₁
      change MeasurableSet[restrictionSigma id (S:Set (Site d))] F at hF₁
      have hF₂ := cylinder_translate_local S B hB (n • z)
      have he : F' = translateSiteField (n • z) ⁻¹' F := by
        ext g; simp [F',V,translateSiteField_iterate]
      rw [← he] at hF₂
      have hi := (Indep_iff _ _ _).mp h F F' hF₁ hF₂
      rw [hV.measure_preimage hFm.nullMeasurableSet] at hi
      change μ (F∩F')=μ F*μ F at hi
      rw [measureReal_def,hi,ENNReal.toReal_mul]
      rfl
    have hF'close : μ.real (F' ∆ E)<ε := by
      change μ.real ((V ⁻¹' F) ∆ E)<ε
      nth_rw 1 [← hInv]
      rw [← preimage_symmDiff, hV.measureReal_preimage (hFm.symmDiff hE).nullMeasurableSet]
      exact hclose'
    have hdiff : μ.real ((F∩F') ∆ E)≤2*ε := by
      apply (measureReal_mono (show (F∩F') ∆ E ⊆ (F ∆ E)∪(F' ∆ E) by grind)
        (measure_ne_top _ _)).trans
      exact (measureReal_union_le _ _).trans (by linarith)
    have hdiff' := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ)
      (hFm.inter hF'm).nullMeasurableSet hE.nullMeasurableSet
    rw [hFF'] at hdiff'
    have hfp := abs_measureReal_sub_le_measureReal_symmDiff (μ := μ) hFm.nullMeasurableSet hE.nullMeasurableSet
    have hf₀ : 0≤μ.real F := measureReal_nonneg
    have hf₁ : μ.real F≤1 := measureReal_le_one
    have hsq : |μ.real F*μ.real F-p*p|≤2*ε := by
      rw [show μ.real F*μ.real F-p*p=(μ.real F-p)*(μ.real F+p) by ring,abs_mul,
        abs_of_nonneg (add_nonneg hf₀ hp₀)]
      exact (mul_le_mul_of_nonneg_right (hfp.trans hclose'.le) (add_nonneg hf₀ hp₀)).trans
        (by nlinarith)
    rw [show p-p*p=(p-μ.real F*μ.real F)+(μ.real F*μ.real F-p*p) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_sub_comm p]; linarith)
  have hzero : p-p*p=0 := by
    by_contra hn
    have hpos : 0 < |p-p*p| := abs_pos.mpr hn
    have hsmall := hnear (|p-p*p|/8) (by positivity)
    linarith
  rcases mul_eq_zero.mp (show p*(1-p)=0 by linarith) with hp|hp
  · have hnull : μ E=0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hp
    exact eventuallyConst_set'.mpr (Or.inl (by simpa using hnull))
  · have hp : μ.real E=1 := by dsimp [p] at hp; linarith
    have hnull : μ Eᶜ=0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by rw [measureReal_compl hE,probReal_univ,hp,sub_self])
    exact eventuallyConst_set'.mpr (Or.inr (by simpa using hnull))

end
end FiniteRange.Games
