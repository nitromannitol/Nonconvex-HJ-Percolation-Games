import FiniteRange.Games.Assembly.LineCorrectionGrowth
import FiniteRange.Games.ColoredRegions
import FiniteRange.Games.WordTail
import FiniteRange.Games.LayerLocality

/-! L9. Chernoff bounds for a bounded scalar functional of a finite
integer neighborhood, with the neighborhood radius and coloring size
explicit. This applies again to truncated interval peaks whose support
grows with the truncation length. -/
open ProbabilityTheory MeasureTheory Filter Set
open scoped NNReal BigOperators
namespace FiniteRange.Games
noncomputable section

def lineNeighborhood (r : ℝ) (x : ℤ) : Set ℤ :=
  {y | |((y-x:ℤ):ℝ)|≤r}

def intervalPoint (right : Bool) (z : ℤ) (i : ℕ) : ℤ :=
  if right then z+(i:ℤ)+1 else z-(i:ℤ)

theorem intervalPoint_injective (right : Bool) (z : ℤ) :
    Function.Injective (intervalPoint right z) := by
  intro i j h
  cases right <;> simp [intervalPoint] at h <;> omega

theorem lineExcessSum_eq_sum (right : Bool) (F : ℤ→ℝ) (n : ℕ) (z : ℤ) :
    lineExcessSum right F n z=∑ i∈Finset.range n, F (intervalPoint right z i) := by
  induction n generalizing z with
  | zero => cases right <;> simp [lineExcessSum,leftIntervalSum,rightIntervalSum]
  | succ n ih =>
    cases right
    · rw [show lineExcessSum false F (n+1) z=F z+lineExcessSum false F n (z-1) by rfl,ih,Finset.sum_range_succ']
      simp only [intervalPoint, Bool.false_eq_true,if_false,Nat.cast_succ,Nat.cast_zero,sub_zero]
      have he (i : ℕ) : z-1-(i:ℤ)=z-((i:ℤ)+1) := by omega
      simp only [he]
      ring
    · rw [show lineExcessSum true F (n+1) z=F (z+1)+lineExcessSum true F n (z+1) by rfl,ih,Finset.sum_range_succ']
      simp only [intervalPoint,if_true,Nat.cast_succ,Nat.cast_zero,add_zero]
      have he (i : ℕ) : z+1+(i:ℤ)+1=z+((i:ℤ)+1)+1 := by omega
      simp only [he]
      ring

variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem line_local_sum_tail (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {ρ r : ℝ} (_hρ : 0≤ρ) (_hr : 0≤r)
    (hdep : ∀ S T : Set ℤ, SeparatedBy (fun x y : ℤ => |((x-y:ℤ):ℝ)|) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (F : Ω→ℤ→ℝ) (hF : ∀ x, Measurable[restrictionSigma g (lineNeighborhood r x)] (fun ω => F ω x))
    {B : ℝ} (hB : 0<B) (hbound : ∀ᵐ ω ∂μ, ∀ x, |F ω x|≤B)
    {K : ℕ} (hK : 0<K) (hsep : ρ+1+2*r≤(K:ℝ)) {η : ℝ} (hη : 0<η)
    (right : Bool) (z : ℤ) (n : ℕ) :
    μ.real {ω | η*n< |∑ i∈Finset.range n,
      (F ω (intervalPoint right z i)-∫ ω', F ω' (intervalPoint right z i) ∂μ)|}≤
      2*(K:ℝ)*Real.exp (-(η^2/(2*(K:ℝ)^2*B^2))*(n:ℝ)) := by
  classical
  let x := intervalPoint right z
  let color := fun i => residueColor (AddMonoidHom.id ℤ) K hK (x i)
  let regions := fun i => lineNeighborhood r (x i)
  have hxsep (i j : ℕ) (hne : i≠j) (hcolor : color i=color j) :
      (K:ℝ)≤|((x i-x j:ℤ):ℝ)| := by
    have hh := residue_separated (AddMonoidHom.id ℤ) K hK (x:=x i) (y:=x j)
      (show x i≠x j from fun h => hne (intervalPoint_injective right z h)) hcolor
    exact_mod_cast hh
  have hrsep : ∀ i∈Finset.range n, ∀ j∈Finset.range n, i≠j → color i=color j →
      ∀ a∈regions i, ∀ b∈regions j, ρ+1≤|((a-b:ℤ):ℝ)| := by
    intro i _ j _ hne hcolor a ha b hb
    have hh := hxsep i j hne hcolor
    change |((a-x i:ℤ):ℝ)|≤r at ha
    change |((b-x j:ℤ):ℝ)|≤r at hb
    have htri := abs_add_le ((x i-a:ℤ):ℝ) ((a-b:ℤ):ℝ)
    have htri' := abs_add_le (((x i-a:ℤ):ℝ)+((a-b:ℤ):ℝ)) ((b-x j:ℤ):ℝ)
    have hh₁ : ((x i-a:ℤ):ℝ)= -((a-x i:ℤ):ℝ) := by push_cast; ring
    have hh₂ : ((x i-a:ℤ):ℝ)+((a-b:ℤ):ℝ)+((b-x j:ℤ):ℝ)=((x i-x j:ℤ):ℝ) := by push_cast; ring
    rw [hh₂] at htri'
    have ha' : |((x i-a:ℤ):ℝ)|≤r := by rwa [hh₁,abs_neg]
    linarith only [hh,htri,htri',ha',hb,hsep]
  let t := η/((K:ℝ)*B^2)
  have ht : 0≤t := by dsimp [t]; positivity
  have hK0 : 0<(K:ℝ) := by exact_mod_cast hK
  have h := colored_region_sum_tail g (fun x y : ℤ => |((x-y:ℤ):ℝ)|)
    (show ρ<ρ+1 by linarith) hdep (Finset.range n) hK color regions hrsep
    (fun i ω => F ω (x i)) (fun i => hF (x i))
    (fun i => (hF (x i)).mono (restrictionSigma_le g hg _) le_rfl) B
    (fun i => hbound.mono fun _ hw => abs_le.mp (hw (x i))) (s:=η*n) ht
  apply h.trans_eq
  congr 1
  congr 1
  have hnorm : ‖B-(-B)‖₊/2=(⟨B,hB.le⟩:ℝ≥0) := by
    apply NNReal.eq
    simp only [NNReal.coe_div,coe_nnnorm,Real.norm_eq_abs,NNReal.coe_ofNat]
    rw [abs_of_nonneg (by linarith)]
    change (B- -B)/2=B
    ring
  rw [hnorm,Finset.card_range]
  push_cast
  change -t*(η*n/K)+(n:ℝ)*B^2*t^2/2= -(η^2/(2*(K:ℝ)^2*B^2))*(n:ℝ)
  dsimp [t]
  field_simp
  ring

/-- Negative mean gives an exponential tail for a positive interval sum.
The bound is uniform in the site and in the interval length. -/
theorem line_negative_sum_tail (g : Ω→PayoffField ℤ I J) (hg : Measurable g)
    {ρ r : ℝ} (hρ : 0≤ρ) (hr : 0≤r)
    (hdep : ∀ S T : Set ℤ, SeparatedBy (fun x y : ℤ => |((x-y:ℤ):ℝ)|) ρ S T →
      Indep (restrictionSigma g S) (restrictionSigma g T) μ)
    (F : Ω→ℤ→ℝ) (hF : ∀ x, Measurable[restrictionSigma g (lineNeighborhood r x)] (fun ω => F ω x))
    {B : ℝ} (hB : 0<B) (hbound : ∀ᵐ ω ∂μ, ∀ x, |F ω x|≤B)
    {η : ℝ} (hη : 0<η) (hmean : ∀ x, (∫ ω, F ω x ∂μ)≤-η)
    (right : Bool) :
    ∃ C c : ℝ, 0<C ∧ 0<c ∧ ∀ z : ℤ, ∀ n : ℕ,
      μ.real {ω | 0<lineExcessSum right (F ω) n z}≤C*Real.exp (-c*n) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (ρ+1+2*r)
  have hK0 : 0<K := by
    have hh : 0<(K:ℝ) := by linarith only [hK,hρ,hr]
    exact_mod_cast hh
  refine ⟨2*K,η^2/(2*(K:ℝ)^2*B^2),by positivity,by positivity,?_⟩
  intro z n
  apply le_trans _ (line_local_sum_tail g hg hρ hr hdep F hF hB hbound hK0 hK.le hη right z n)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  change 0<lineExcessSum right (F ω) n z at hw
  rw [lineExcessSum_eq_sum] at hw
  have hh : (∑ i∈Finset.range n, ∫ ω', F ω' (intervalPoint right z i) ∂μ)≤-η*(n:ℝ) := by
    calc
      _ ≤ ∑ _i∈Finset.range n, -η := Finset.sum_le_sum fun i _ => hmean _
      _ = _ := by simp; ring
  change η*(n:ℝ)< |∑ i∈Finset.range n,
    (F ω (intervalPoint right z i)-∫ ω', F ω' (intervalPoint right z i) ∂μ)|
  rw [Finset.sum_sub_distrib]
  linarith only [hh,hw,le_abs_self ((∑ i∈Finset.range n,F ω (intervalPoint right z i))-
    ∑ i∈Finset.range n,∫ ω', F ω' (intervalPoint right z i) ∂μ)]

end
end FiniteRange.Games
