import FiniteRange.Games.OrientedConcentration

/-! O1: abstract the revealing-layer martingale to any measurable local
functional whose value changes by at most a fixed amount on deleting
a band. This also handles a turn tree with positive expected progress,
where large backward jumps can occur. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [AddCommGroup X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def deleteLevelBand (height : X →+ ℤ) (x : X) (k R : ℕ) (g : PayoffField X I J) : PayoffField X I J :=
  fun y => if height x+k≤height y∧height y≤height x+k+R then 0 else g y

theorem local_functional_mgf (g : Ω → PayoffField X I J) (hg : Measurable g)
    (height : X →+ ℤ) (x : X) (N R : ℕ) (F : PayoffField X I J → ℝ) (hF : Measurable F)
    (hlocal : ∀ f f', (∀ y∈revealedLevels height x N, f y=f' y) → F f=F f')
    {B L : ℝ} (hB : 0≤B) (hL : 0<L) (hbound : ∀ᵐ ω ∂μ, |F (g ω)|≤B)
    (hdep : ∀ k<N, Indep (restrictionSigma g (revealedLevels height x (k+1)))
      (restrictionSigma g (futureLevels height x k R)) μ)
    (hdel : ∀ k<N, ∀ᵐ ω ∂μ, |F (g ω)-F (deleteLevelBand height x k R (g ω))|≤L) :
    HasSubgaussianMGF (fun ω => F (g ω)-∫ ω', F (g ω') ∂μ)
      ⟨(N:ℝ)*(2*L)^2,by positivity⟩ μ := by
  classical
  let m (k : ℕ) := restrictionSigma g (revealedLevels height x k)
  let G := fun ω => F (g ω)
  have hGi : Integrable G μ := Integrable.of_mem_Icc (-B) B (hF.comp hg).aemeasurable
    (hbound.mono fun ω h => abs_le.mp h)
  have hmono : Monotone m := by
    intro k l hkl
    apply restrictionSigma_subset
    intro y hy
    exact ⟨hy.1,hy.2.trans_le (by exact_mod_cast add_le_add_right (Int.ofNat_le.mpr hkl) (height x))⟩
  have hm (k : ℕ) : m k≤‹MeasurableSpace Ω› := restrictionSigma_le g hg _
  have hm0 : m 0=⊥ := by
    have he : revealedLevels height x 0=∅ := by ext y; simp [revealedLevels]
    change restrictionSigma g (revealedLevels height x 0)=⊥
    rw [he,restrictionSigma_empty]
  have hmN : StronglyMeasurable[m N] G := by
    let S := revealedLevels height x N
    have he : G=fun ω => F (zeroOutside S (restrictField g S ω)) := by
      funext ω
      apply hlocal
      intro y hy
      simp [zeroOutside,restrictField,show y∈S from hy]
    rw [he]
    have hr : Measurable[m N] (restrictField g S) := by
      rw [show m N=MeasurableSpace.comap (restrictField g S) inferInstance from restrictionSigma_comap g S]
      exact comap_measurable _
    exact ((hF.comp (zeroOutside_measurable S)).comp hr).stronglyMeasurable
  apply bounded_reveal_subGaussian G hGi hB (show 0<2*L by positivity) hbound m hm hmono N hm0 hmN
  intro k hk
  let S := revealedLevels height x k
  let T := revealedLevels height x (k+1)
  let V := futureLevels height x k R
  let Xold := restrictField g S
  let Xnew := restrictField g T
  let Z := restrictField g V
  have hST : S⊆T := by intro y hy; exact ⟨hy.1,by dsimp [S,T,revealedLevels] at *; omega⟩
  let retr : (T → SiteVector I J) → (S → SiteVector I J) := fun a y => a ⟨y,hST y.property⟩
  have hretr : Measurable retr := measurable_pi_iff.mpr fun y => measurable_pi_apply (⟨y,hST y.property⟩:T)
  have hind : IndepFun Xnew Z μ := by
    rw [IndepFun_iff_Indep,← restrictionSigma_comap,← restrictionSigma_comap]
    exact hdep k hk
  have hind' : IndepFun (fun ω => (Xold ω,Xnew ω)) Z μ :=
    hind.comp (hretr.prodMk measurable_id) measurable_id
  let rebuild (a : (S→SiteVector I J)×(V→SiteVector I J)) : PayoffField X I J :=
    fun y => if h : y∈S then a.1 ⟨y,h⟩ else if h : y∈V then a.2 ⟨y,h⟩ else 0
  have hreb : Measurable rebuild := by
    apply measurable_pi_iff.mpr
    intro y
    by_cases hy : y∈S
    · simpa [rebuild,hy,Function.comp_def] using ((measurable_pi_apply (⟨y,hy⟩:S)).comp measurable_fst)
    · by_cases hz : y∈V
      · simpa [rebuild,hy,hz,Function.comp_def] using ((measurable_pi_apply (⟨y,hz⟩:V)).comp measurable_snd)
      · simpa [rebuild,hy,hz,Function.comp_def] using (measurable_const : Measurable (fun _ : (S→SiteVector I J)×(V→SiteVector I J) => (0:SiteVector I J)))
  let H := fun a => max (-(B+L)) (min (B+L) (F (rebuild a)))
  have hH : Measurable H := measurable_const.max (measurable_const.min (hF.comp hreb))
  have hHbound (a : (S→SiteVector I J)×(V→SiteVector I J)) : |H a|≤B+L :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let W := fun ω => H (Xold ω,Z ω)
  have hWi : Integrable W μ := Integrable.of_mem_Icc (-(B+L)) (B+L)
    (hH.comp ((restrictField_measurable g hg S).prodMk (restrictField_measurable g hg V))).aemeasurable
    (Eventually.of_forall fun ω => abs_le.mp (hHbound _))
  have hcan := deleted_condExp_equal Xold Xnew Z (restrictField_measurable g hg S)
    (restrictField_measurable g hg T) (restrictField_measurable g hg V) hind' H hH (by positivity) hHbound
  have hsigma : MeasurableSpace.comap (fun ω => (Xold ω,Xnew ω)) inferInstance=m (k+1) := by
    rw [show m (k+1)=MeasurableSpace.comap Xnew inferInstance from restrictionSigma_comap g T]
    apply le_antisymm
    · exact ((hretr.prodMk measurable_id).comp (comap_measurable Xnew)).comap_le
    · exact (measurable_snd.comp (comap_measurable (fun ω => (Xold ω,Xnew ω)))).comap_le
  rw [hsigma,← restrictionSigma_comap] at hcan
  have hdiff : ∀ᵐ ω ∂μ, |G ω-W ω|≤L := by
    filter_upwards [hbound,hdel k hk] with ω hω hδ
    have he : F (deleteLevelBand height x k R (g ω))=F (rebuild (Xold ω,Z ω)) := by
      apply hlocal
      intro y hy
      by_cases hS : y∈S
      · have hn : ¬(height x+k≤height y∧height y≤height x+k+R) := by dsimp [S,revealedLevels] at hS; omega
        simp [deleteLevelBand,rebuild,hS,hn,Xold,restrictField]
      · by_cases hV : y∈V
        · have hn : ¬(height x+k≤height y∧height y≤height x+k+R) := by dsimp [V,futureLevels] at hV; omega
          simp [deleteLevelBand,rebuild,hS,hV,hn,Z,restrictField]
        · have hn : height x+k≤height y∧height y≤height x+k+R := by
            dsimp [S,V,revealedLevels,futureLevels] at hS hV
            dsimp [revealedLevels] at hy
            omega
          simp [deleteLevelBand,rebuild,hS,hV,hn]
    have hB' : |F (deleteLevelBand height x k R (g ω))|≤B+L := by
      have hh := abs_sub (F (g ω)) (F (g ω)-F (deleteLevelBand height x k R (g ω)))
      rw [sub_sub_cancel] at hh
      linarith
    have hW : W ω=F (deleteLevelBand height x k R (g ω)) := by
      dsimp [W,H]
      rw [← he,min_eq_right (abs_le.mp hB').2,max_eq_right (abs_le.mp hB').1]
    rwa [hW]
  exact layer_increment_bound G W hGi hWi hdiff hcan.symm

end
end FiniteRange.Games
