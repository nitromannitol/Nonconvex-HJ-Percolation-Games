import FiniteRange.Games.WordSites
import FiniteRange.Games.ColoredConcentration
import Mathlib.Data.Int.Basic

/-! S3: exponential deviation of the ordinary payments along each
deterministic word, after charging exceptional steps. The spatial
separation comes from distinct record heights in one residue class. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace FiniteRange.Games

noncomputable section

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

theorem recordSites_length_le (height : X →+ ℤ) (w : MoveWord X) (x : X) (d : ℤ) :
    (recordSites height x d w).length ≤ (ordinarySites x w).length := by
  induction w generalizing x d with
  | nil => simp [recordSites,ordinarySites]
  | cons a w ih =>
    obtain ⟨r,v⟩ := a
    have hh := ih (x+v) (max 0 (d-height v))
    cases r
    · simpa [recordSites,ordinarySites] using hh
    · simp only [recordSites,ordinarySites,Bool.true_and,if_true,List.length_cons]
      split
      · simpa only [List.length_cons] using Nat.succ_le_succ hh
      · omega

theorem recordSites_nodup (height : X →+ ℤ) (w : MoveWord X)
    (hstep : ∀ a ∈ w, a.1=true → 1≤height a.2) (x : X) :
    (recordSites height x 0 w).Nodup := by
  have h := recordSites_strict height w hstep x 0 le_rfl
  have hn : ((recordSites height x 0 w).map height).Nodup :=
    h.imp (fun h => ne_of_lt h)
  exact List.Nodup.of_map height hn

def residueColor (height : X →+ ℤ) (K : ℕ) (hK : 0<K) (x : X) : Fin K :=
  ⟨(height x%(K:ℤ)).toNat,by
    have hi : (0:ℤ)<K := by exact_mod_cast hK
    have hnon := Int.emod_nonneg (height x) hi.ne'
    have hlt := Int.emod_lt_of_pos (height x) hi
    omega⟩

theorem residue_separated (height : X →+ ℤ) (K : ℕ) (hK : 0<K)
    {x y : X} (hne : height x≠height y)
    (hc : residueColor height K hK x=residueColor height K hK y) :
    (K:ℤ)≤|height x-height y| := by
  have he := congrArg Fin.val hc
  have hK' : (0:ℤ)<K := by exact_mod_cast hK
  have hx := Int.emod_nonneg (height x) hK'.ne'
  have hy := Int.emod_nonneg (height y) hK'.ne'
  change (height x%(K:ℤ)).toNat=(height y%(K:ℤ)).toNat at he
  have hm : height x%(K:ℤ)=height y%(K:ℤ) := by omega
  have hd : (K:ℤ) ∣ height x-height y := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hm)
  obtain ⟨j,hj⟩ := hd
  have hj' : j≠0 := by intro h; rw [h,mul_zero] at hj; exact hne (sub_eq_zero.mp hj)
  have habs : 1≤|j| := by
    rcases lt_or_gt_of_ne hj' with h|h
    · rw [abs_of_neg h]; omega
    · rw [abs_of_pos h]; omega
  rw [hj,abs_mul,abs_of_nonneg hK'.le]
  nlinarith [mul_le_mul_of_nonneg_left habs hK'.le]

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The ordinary steps of a fixed word have the stated exponential tail,
with a charge proportional to the number of exceptional steps. For a
suitable small fixed t this has the form needed to sum over all words. -/
theorem fixed_word_tail (g : Ω → PayoffField X I J) (distFn : X → X → ℝ)
    {ρ r H : ℝ} (hr : ρ<r) (hH : 0<H)
    (hdep : ∀ S T : Set X, SeparatedBy distFn ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (height : X →+ ℤ) {K : ℕ} (hK : 0<K) (hKr : H*r≤K)
    (hmetric : ∀ x y, |((height x-height y:ℤ):ℝ)|≤H*distFn x y)
    (w : MoveWord X) (C : ℕ)
    (hstep : ∀ a ∈ w, (a.1=true → 1≤height a.2)∧(a.1=false → -(C:ℤ)≤height a.2))
    (x : X) (f : SiteVector I J → ℝ) (hf : Measurable f) (hg : Measurable g)
    (M : ℝ) (hM : ∀ x, ∀ᵐ ω ∂μ, f (g ω x)∈Set.Icc (-M) M)
    {B : ℝ} (hB : 0≤B)
    (hcenter : ∀ᵐ ω ∂μ, ∀ x, |f (g ω x)-∫ ω',f (g ω' x) ∂μ|≤B)
    {t s : ℝ} (ht : 0≤t) :
    μ.real {ω | s+B*C*wordExceptions (heightWord height w) <
      |((ordinarySites x w).map (fun y => f (g ω y)-∫ ω', f (g ω' y) ∂μ)).sum|} ≤
      2*(K:ℝ)*Real.exp (-t*(s/K)+((ordinarySites x w).length:ℝ)*
        ((‖M-(-M)‖₊/2)^2:ℝ≥0)*t^2/2) := by
  classical
  let R := recordSites height x 0 w
  let S := R.toFinset
  let A := fun y ω => f (g ω y)-∫ ω',f (g ω' y) ∂μ
  have hnd := recordSites_nodup height w (fun a ha => (hstep a ha).1) x
  have hnd' : (R.map height).Nodup :=
    (recordSites_strict height w (fun a ha => (hstep a ha).1) x 0 le_rfl).imp
      (fun h => ne_of_lt h)
  have hsep : ∀ u∈S, ∀ v∈S, u≠v →
      residueColor height K hK u=residueColor height K hK v → r≤distFn u v := by
    intro u hu v hv huv hc
    have hne : height u≠height v := by
      intro he
      exact huv (List.inj_on_of_nodup_map hnd' (List.mem_toFinset.mp hu) (List.mem_toFinset.mp hv) he)
    have hh := residue_separated height K hK hne hc
    have hh' : (K:ℝ)≤|((height u-height v:ℤ):ℝ)| := by exact_mod_cast hh
    exact le_of_mul_le_mul_left (hKr.trans (hh'.trans (hmetric u v))) hH
  have hrec := colored_site_sum_tail g distFn hr hdep S hK (residueColor height K hK)
    hsep f hf hg M hM ht (s := s)
  have hs : ∀ᵐ ω ∂μ, (s+B*C*wordExceptions (heightWord height w) <
      |((ordinarySites x w).map (fun y => A y ω)).sum|) →
        s< |∑ y ∈ S,A y ω| := by
    filter_upwards [hcenter] with ω hω hhigh
    have herror := ordinary_sum_record_error height w C hstep x (fun y => A y ω) hB hω
    have hsum : ((R.map (fun y => A y ω)).sum) = ∑ y ∈ S,A y ω :=
      (List.sum_toFinset _ hnd).symm
    have htri := abs_sub_abs_le_abs_sub ((ordinarySites x w).map (fun y => A y ω)).sum
      ((R.map (fun y => A y ω)).sum)
    rw [hsum] at htri
    change |((ordinarySites x w).map (fun y => A y ω)).sum-((R.map (fun y => A y ω)).sum)| ≤ _ at herror
    rw [hsum] at herror
    linarith
  have hm := measure_mono_ae hs
  have hprob : μ.real {ω | s+B*C*wordExceptions (heightWord height w) <
      |((ordinarySites x w).map (fun y => A y ω)).sum|} ≤
      μ.real {ω | s< |∑ y ∈ S,A y ω|} :=
    ENNReal.toReal_mono (measure_ne_top _ _) hm
  have hlen : S.card≤(ordinarySites x w).length := by
    rw [List.toFinset_card_of_nodup hnd]
    exact recordSites_length_le height w x 0
  apply hprob.trans (hrec.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hh : (S.card:ℝ)≤(ordinarySites x w).length := by exact_mod_cast hlen
  gcongr

end
end FiniteRange.Games
