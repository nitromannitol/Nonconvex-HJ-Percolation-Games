import FiniteRange.Games.LayerLocality
import FiniteRange.Games.LayerConditioning
import FiniteRange.Games.LayerConcentration
import FiniteRange.Games.Affine

/-! O1: genuine finite-horizon total concentration for a bounded field
whose disjoint lower and upper integer level sets are independent after
leaving a fixed gap. Strict progress gives the uniform deletion effect. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace FiniteRange.Games

noncomputable section

variable {Ω X I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [AddCommGroup X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

def revealedLevels (height : X →+ ℤ) (x : X) (k : ℕ) : Set X :=
  {y | height x≤height y ∧ height y<height x+k}

def futureLevels (height : X →+ ℤ) (x : X) (k R : ℕ) : Set X :=
  {y | height x+k+R<height y}

/-- Independent-site layers supply independence of the tuple of old and
newly revealed sites from the entire future beyond the removed band. -/
theorem oriented_total_mgf (q : I → J → X) (g : Ω → PayoffField X I J)
    (hg : Measurable g) (height : X →+ ℤ) (U R : ℕ)
    (hstep : ∀ i j, 1≤height (q i j)∧height (q i j)≤U)
    (M : ℝ) (hM : 0<M) (hb : ∀ᵐ ω ∂μ, ∀ x i j, |g ω x i j|≤M)
    (cost : I → J → ℝ) (C : ℝ) (hC : 0≤C) (hcost : ∀ i j, |cost i j|≤C)
    (rule : Rule) (n : ℕ) (x : X)
    (hdep : ∀ k, Indep (restrictionSigma g (revealedLevels height x (k+1)))
      (restrictionSigma g (futureLevels height x k R)) μ) :
    HasSubgaussianMGF (fun ω =>
      (latticeGame q (fun y i j => g ω y i j-cost i j)).total rule n x-
      ∫ ω', (latticeGame q (fun y i j => g ω' y i j-cost i j)).total rule n x ∂μ)
      ⟨((U*n+1:ℕ):ℝ)*(2*M*(R+1))^2,by positivity⟩ μ := by
  classical
  let F := fun ω => (latticeGame q (fun y i j => g ω y i j-cost i j)).total rule n x
  let m (k : ℕ) := restrictionSigma g (revealedLevels height x k)
  let N := U*n+1
  let B := (M+C)*n
  have hB : 0≤B := by positivity
  have hF : Measurable F := measurable_evaluation (fun x i j => x+q i j) _
    (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hg))).sub_const _))
    rule 1 1 n x
  have hpay (ω : Ω) (hω : ∀ y i j, |g ω y i j|≤M) :
      ∀ y i j, |g ω y i j-cost i j|≤M+C := by
    intro y i j
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hω y i j,hcost i j])
  have hbound : ∀ᵐ ω ∂μ, |F ω|≤B := hb.mono fun ω hω =>
    (latticeGame q (fun y i j => g ω y i j-cost i j)).total_bound rule (hpay ω hω) n x
  have hFi : Integrable F μ := Integrable.of_mem_Icc (-B) B hF.aemeasurable
    (hbound.mono fun ω hω => abs_le.mp hω)
  have hnext (y : X) (i : I) (j : J) : height y≤height (y+q i j)∧height (y+q i j)≤height y+U := by
    rw [map_add]
    have h := hstep i j
    omega
  have hmono : Monotone m := by
    intro k l hkl
    apply restrictionSigma_subset
    intro y hy
    exact ⟨hy.1,hy.2.trans_le (by exact_mod_cast add_le_add_right (Int.ofNat_le.mpr hkl) (height x))⟩
  have hm (k : ℕ) : m k≤‹MeasurableSpace Ω› := restrictionSigma_le g hg _
  have hm0 : m 0=⊥ := by
    have he : revealedLevels height x 0=∅ := by
      ext y
      simp [revealedLevels]
    change restrictionSigma g (revealedLevels height x 0)=⊥
    rw [he,restrictionSigma_empty]
  have hmN : StronglyMeasurable[m N] F := by
    let H := fun ω => zeroOutside (revealedLevels height x N) (restrictField g _ ω)
    have he : F = fun ω => (latticeGame q (fun y i j => H ω y i j-cost i j)).total rule n x := by
      funext ω
      change (latticeGame q (fun y i j => g ω y i j-cost i j)).total rule n x = _
      refine Game.oriented_total_local (latticeGame q (fun y i j => g ω y i j-cost i j))
        (latticeGame q (fun y i j => H ω y i j-cost i j)) rule height (U:ℤ)
        (by positivity) (fun _ _ _ => rfl) hnext n x ?_
      intro y hy hz i j
      have hy' : y∈revealedLevels height x N := by
        refine ⟨hy,?_⟩
        dsimp [N]; push_cast; omega
      simp [H,zeroOutside,restrictField,hy',latticeGame]
    rw [he]
    have hread : Measurable[m N] (restrictField g (revealedLevels height x N)) := by
      rw [show m N=MeasurableSpace.comap (restrictField g (revealedLevels height x N)) inferInstance from
        restrictionSigma_comap g _]
      exact comap_measurable _
    have hval : Measurable (fun z : revealedLevels height x N → SiteVector I J =>
        (latticeGame q (fun y i j => zeroOutside _ z y i j-cost i j)).total rule n x) :=
      measurable_evaluation (fun x i j => x+q i j) _
        (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
          (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
            ((measurable_pi_apply x).comp (zeroOutside_measurable _)))).sub_const _)) rule 1 1 n x
    exact (hval.comp hread).stronglyMeasurable
  apply bounded_reveal_subGaussian F hFi hB (show 0<2*M*(R+1) by positivity) hbound m hm hmono N hm0 hmN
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
    exact hdep k
  have hind' : IndepFun (fun ω => (Xold ω,Xnew ω)) Z μ := hind.comp
    (hretr.prodMk measurable_id) measurable_id
  let rebuild (a : (S → SiteVector I J)×(V → SiteVector I J)) : PayoffField X I J :=
    fun y => if h : y∈S then a.1 ⟨y,h⟩ else if h : y∈V then a.2 ⟨y,h⟩ else 0
  have hreb : Measurable rebuild := by
    apply measurable_pi_iff.mpr
    intro y
    by_cases hy : y∈S
    · simpa [rebuild,hy,Function.comp_def] using ((measurable_pi_apply (⟨y,hy⟩:S)).comp measurable_fst)
    · by_cases hz : y∈V
      · simpa [rebuild,hy,hz,Function.comp_def] using ((measurable_pi_apply (⟨y,hz⟩:V)).comp measurable_snd)
      · simpa [rebuild,hy,hz,Function.comp_def] using (measurable_const : Measurable (fun _ : (S → SiteVector I J)×(V → SiteVector I J) => (0:SiteVector I J)))
  let L := fun a => (latticeGame q (fun y i j => rebuild a y i j-cost i j)).total rule n x
  have hL : Measurable L := measurable_evaluation (fun x i j => x+q i j) _
    (measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j =>
      (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_pi_apply x).comp hreb))).sub_const _))
    rule 1 1 n x
  let clamp := fun a => max (-B) (min B (L a))
  have hclamp : Measurable clamp := measurable_const.max (measurable_const.min hL)
  have hclampBound (a : (S → SiteVector I J)×(V → SiteVector I J)) : |clamp a|≤B := by
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let G := fun ω => clamp (Xold ω,Z ω)
  have hG : Integrable G μ := Integrable.of_mem_Icc (-B) B
    (hclamp.comp ((restrictField_measurable g hg S).prodMk (restrictField_measurable g hg V))).aemeasurable
    (Filter.Eventually.of_forall fun ω => abs_le.mp (hclampBound _))
  have hcan := deleted_condExp_equal Xold Xnew Z (restrictField_measurable g hg S)
    (restrictField_measurable g hg T) (restrictField_measurable g hg V) hind' clamp hclamp hB hclampBound
  have hsigma : MeasurableSpace.comap (fun ω => (Xold ω,Xnew ω)) inferInstance = m (k+1) := by
    rw [show m (k+1)=MeasurableSpace.comap Xnew inferInstance from restrictionSigma_comap g T]
    apply le_antisymm
    · exact ((hretr.prodMk measurable_id).comp (comap_measurable Xnew)).comap_le
    · exact (measurable_snd.comp (comap_measurable (fun ω => (Xold ω,Xnew ω)))).comap_le
  rw [hsigma,← restrictionSigma_comap] at hcan
  have hdiff : ∀ᵐ ω ∂μ, |F ω-G ω|≤M*(R+1) := by
    filter_upwards [hb] with ω hω
    let D := latticeGame q (fun y i j =>
      (if height x+k≤height y ∧ height y≤height x+k+R then 0 else g ω y i j)-cost i j)
    have hDel := (latticeGame q (fun y i j => g ω y i j-cost i j)).oriented_band_comparison D rule height
      (height x+k) (height x+k+R) (by omega) (fun _ _ _ => rfl)
      (fun y i j => by
        change height y<height (y+q i j)
        rw [map_add]
        have h := hstep i j
        omega)
      hM.le (fun y i j => by
        change |(g ω y i j-cost i j)-((if height x+k≤height y ∧ height y≤height x+k+R then 0 else g ω y i j)-cost i j)|≤M
        split <;> simp_all [hM.le]) (fun y hy i j => by simp [D,latticeGame,hy]) n x
    have hDpay (y : X) (i : I) (j : J) : |D.reward y i j|≤M+C := by
      change |(if height x+k≤height y ∧ height y≤height x+k+R then 0 else g ω y i j)-cost i j|≤M+C
      split
      · simp only [zero_sub,abs_neg]; linarith [hcost i j]
      · exact hpay ω hω y i j
    have hD := D.total_bound rule hDpay n x
    have hEq : D.total rule n x=L (Xold ω,Z ω) := by
      change D.total rule n x=(latticeGame q (fun y i j => rebuild (Xold ω,Z ω) y i j-cost i j)).total rule n x
      refine Game.oriented_total_local D (latticeGame q (fun y i j => rebuild (Xold ω,Z ω) y i j-cost i j))
        rule height (U:ℤ) (by positivity) (fun _ _ _ => rfl) hnext n x ?_
      intro y hy hz i j
      by_cases hS : y∈S
      · have hh : ¬(height x+k≤height y ∧ height y≤height x+k+R) := by dsimp [S,revealedLevels] at hS; omega
        simp [D,L,latticeGame,rebuild,hS,hh,Xold,restrictField]
      · by_cases hV : y∈V
        · have hh : ¬(height x+k≤height y ∧ height y≤height x+k+R) := by dsimp [V,futureLevels] at hV; omega
          simp [D,L,latticeGame,rebuild,hS,hV,hh,Z,restrictField]
        · have hh : height x+k≤height y ∧ height y≤height x+k+R := by
            dsimp [S,V,revealedLevels,futureLevels] at hS hV; omega
          simp [D,L,latticeGame,rebuild,hS,hV,hh]
    have hcEq : G ω=D.total rule n x := by
      dsimp [G,clamp]
      rw [← hEq,min_eq_right (abs_le.mp hD).2,max_eq_right (abs_le.mp hD).1]
    rw [hcEq]
    change |(latticeGame q (fun y i j => g ω y i j-cost i j)).total rule n x-D.total rule n x|≤_
    convert hDel using 1
    push_cast
    ring
  simpa only [mul_assoc] using layer_increment_bound F G hFi hG hdiff hcan.symm

end
end FiniteRange.Games
