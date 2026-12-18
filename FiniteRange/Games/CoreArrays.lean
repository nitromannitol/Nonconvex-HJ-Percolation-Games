import FiniteRange.Games.CoreDeletion
import FiniteRange.Games.SelfBoundingX15
import FiniteRange.Games.LayerLocality

/-! O2: the actual independent core arrays, zero outside their respective
cores, are a finite family of independent coordinates. Reconstruction
clamps every input entry to [0,B] before using it, so the weak
self-bounding hypothesis holds on the full product of inputs. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games

noncomputable section

variable {Ω X A K : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [AddCommGroup X] [DecidableEq X] [Fintype A] [Nonempty A] [Fintype K] [Nonempty K] [DecidableEq K]

def clampPayment (B : ℝ) (r : ℝ) : ℝ := max 0 (min B r)

def coreArray (S : Finset X) (g : Ω → X → A → ℝ) (ω : Ω) (x : X) (i : A) : ℝ :=
  if x∈S then g ω x i else 0

def coreReconstruct (B : ℝ) (cores : K → Finset X) (z : K → X → A → ℝ) (x : X) (a : A) : ℝ :=
  ∑ i, if x∈cores i then clampPayment B (z i x a) else 0

theorem coreReconstruct_single (B : ℝ) (cores : K → Finset X) (z : K → X → A → ℝ)
    (hd : Pairwise (fun i j => Disjoint (cores i) (cores j))) (i : K) {x : X} (hx : x∈cores i) (a : A) :
    coreReconstruct B cores z x a=clampPayment B (z i x a) := by
  classical
  unfold coreReconstruct
  rw [Finset.sum_eq_single i]
  · simp [hx]
  · intro j hj hji
    exact if_neg (fun h => Finset.disjoint_left.mp (hd hji) h hx)
  · simp

theorem coreReconstruct_bound (B : ℝ) (hB : 0≤B) (cores : K → Finset X)
    (z : K → X → A → ℝ) (hd : Pairwise (fun i j => Disjoint (cores i) (cores j))) (x : X) (a : A) :
    0≤coreReconstruct B cores z x a ∧ coreReconstruct B cores z x a≤B := by
  classical
  by_cases h : ∃ i, x∈cores i
  · obtain ⟨i,hi⟩ := h
    rw [coreReconstruct_single B cores z hd i hi]
    exact ⟨le_max_left _ _,max_le hB (min_le_left _ _)⟩
  · have hh : ∀ i, x∉cores i := not_exists.mp h
    simp [coreReconstruct,hh,hB]

theorem coreReconstruct_measurable (B : ℝ) (cores : K → Finset X) :
    Measurable (coreReconstruct B cores : (K → X → A → ℝ) → X → A → ℝ) := by
  classical
  apply measurable_pi_iff.mpr
  intro x
  apply measurable_pi_iff.mpr
  intro a
  apply Finset.measurable_sum
  intro i hi
  by_cases hx : x∈cores i
  · simp only [coreReconstruct,hx,if_true,clampPayment]
    exact measurable_const.max (measurable_const.min ((measurable_pi_apply a).comp
      ((measurable_pi_apply x).comp (measurable_pi_apply i))))
  · simp [hx]

theorem coreReconstruct_delete (B : ℝ) (cores : K → Finset X) (z : K → X → A → ℝ)
    (hd : Pairwise (fun i j => Disjoint (cores i) (cores j))) (i : K) (hB : 0≤B) :
    coreReconstruct B cores (Function.update z i 0) = deleteCore (coreReconstruct B cores z) (cores i) := by
  classical
  funext x a
  by_cases hx : x∈cores i
  · rw [coreReconstruct_single B cores _ hd i hx]
    simp [deleteCore,hx,clampPayment,hB]
  · by_cases h : ∃ j, x∈cores j
    · obtain ⟨j,hj⟩ := h
      have hji : j≠i := fun he => hx (he ▸ hj)
      rw [coreReconstruct_single B cores _ hd j hj]
      simp [deleteCore,hx,Function.update_of_ne hji,coreReconstruct_single B cores z hd j hj]
    · simp [coreReconstruct,deleteCore,hx,not_exists.mp h]

/-- The core arrays are measurable functions of their respective site
restriction sigma fields. Disjoint separated support then supplies the
independent coordinate family. -/
theorem coreArray_measurable_restriction (g : Ω → X → A → ℝ) (S : Finset X) :
    Measurable[restrictionSigma (fun ω x i (_ : Unit) => g ω x i) (S:Set X)] (coreArray S g) := by
  classical
  apply (@measurable_pi_iff _ _ _ (restrictionSigma (fun ω x i (_ : Unit) => g ω x i) (S:Set X)) _ _).mpr
  intro x
  apply (@measurable_pi_iff _ _ _ (restrictionSigma (fun ω x i (_ : Unit) => g ω x i) (S:Set X)) _ _).mpr
  intro i
  by_cases hx : x∈S
  · have hsite : Measurable[restrictionSigma (fun ω x i (_ : Unit) => g ω x i) (S:Set X)]
      (fun ω => (fun i (_ : Unit) => g ω x i)) := measurable_iff_comap_le.mpr
        (le_iSup (fun y : (S:Set X) => MeasurableSpace.comap (fun ω => fun i (_ : Unit) => g ω y i) inferInstance) ⟨x,hx⟩)
    simpa [coreArray,hx,Function.comp_def] using ((measurable_pi_apply ()).comp ((measurable_pi_apply i).comp hsite))
  · simp [coreArray,hx]

/-- X15 applied to the genuine simple-path maximum of independent core
arrays, with the exact pointwise squared effect bound already proved. -/
theorem coreArray_simpleValue_tail (q : A → X) (B : ℝ) (hB : 0<B) (cores : K → Finset X)
    (hd : Pairwise (fun i j => Disjoint (cores i) (cores j))) (s n : ℕ)
    (hs : 0<s) (hn : 0<n) (hsize : ∀ i, (cores i).card≤s)
    (g : K → Ω → X → A → ℝ) (hm : ∀ i, Measurable (g i)) (hind : iIndepFun g μ)
    (c : ℝ) (hc : 0≤c) (x : X) (hX15 : X15SelfBoundingFor μ K (X → A → ℝ)) (t : ℝ) (ht : 0<t) :
    μ.real {ω | (∫ ω', simpleValue q (fun y a => coreReconstruct B cores (fun i => g i ω') y a-c) x n ∂μ)+t≤
      simpleValue q (fun y a => coreReconstruct B cores (fun i => g i ω) y a-c) x n} ≤
      Real.exp (-(t^2)/(2*(B^2*s*n))) := by
  classical
  let F := fun z : K → X → A → ℝ => simpleValue q (fun y a => coreReconstruct B cores z y a-c) x n
  let Fomit := fun i z => F (Function.update z i 0)
  have hF : Measurable F := by
    apply measurable_finiteMax
    intro w
    exact pathReward_measurable q _ (measurable_pi_iff.mpr fun y => measurable_pi_iff.mpr fun a =>
      (((measurable_pi_apply a).comp ((measurable_pi_apply y).comp (coreReconstruct_measurable B cores)))).sub_const _) x w
  have hfomit (i : K) : Measurable (Fomit i) := by
    apply hF.comp
    apply measurable_pi_iff.mpr
    intro j
    by_cases h : j=i
    · subst j; simp [Function.update_self]
    · simp [Function.update_of_ne h]; exact measurable_pi_apply j
  have hzero (z : K → X → A → ℝ) : 0≤F z := simpleValue_nonneg _ _ _ _
  have hbound (z : K → X → A → ℝ) : F z≤B*n := by
    obtain ⟨w,hw,hs,he⟩ := simpleValue_attained q (fun y a => coreReconstruct B cores z y a-c) x n
    change pathReward q (fun y a => coreReconstruct B cores z y a-c) x w=F z at he
    rw [← he,pathReward_adjust]
    have hh := (pathReward_bound q _ (coreReconstruct_bound B hB.le cores z hd) x w).2
    have hh' : (w.length:ℝ)≤n := by exact_mod_cast hw
    nlinarith
  have hi : Integrable (fun ω => F (fun i => g i ω)) μ := Integrable.of_mem_Icc 0 (B*n)
    (hF.comp (measurable_pi_iff.mpr hm)).aemeasurable (Filter.Eventually.of_forall fun ω => ⟨hzero _,hbound _⟩)
  have hsame (i : K) (z z' : K → X → A → ℝ) (h : ∀ j≠i, z j=z' j) : Fomit i z=Fomit i z' := by
    apply congrArg F
    funext j
    by_cases hj : j=i
    · subst j; simp
    · simpa [Function.update_of_ne hj] using h j hj
  have hsb (z : K → X → A → ℝ) := simpleValue_weak_self_bounding q (coreReconstruct B cores z)
    cores hd x n s hB.le (coreReconstruct_bound B hB.le cores z hd) hsize c
  have he (i : K) (z : K → X → A → ℝ) :
      Fomit i z=simpleValue q (fun x a => deleteCore (coreReconstruct B cores z) (cores i) x a-c) x n := by
    simp only [Fomit,F,coreReconstruct_delete B cores z hd i hB.le]
  have hmono : ∀ i z, Fomit i z≤F z := fun i z => by rw [he]; exact (hsb z).1 i
  have hsq : ∀ z, (∑ i, (F z-Fomit i z)^2)≤B^2*s*n := by
    intro z
    simp_rw [he]
    exact (hsb z).2
  exact hX15 g hm hind F Fomit hF hfomit hzero hi hsame hmono _
    (by positivity) hsq t ht

end
end FiniteRange.Games
