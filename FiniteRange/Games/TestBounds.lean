import FiniteRange.Games.TestProbability

/-! C3–C5: actual probabilities of the two rectangle tests at the common
rounded widths, and the resulting simultaneous per-sample value bounds.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BigOperators

namespace FiniteRange.Games.Counterexample

noncomputable section

private theorem association_three_increasing (p : unitInterval) (S : Finset (PlaneSite×Bool))
    (E F G : Set (BondField PlaneSite)) (hE : ReadsOnly E S) (hF : ReadsOnly F S) (hG : ReadsOnly G S)
    (he : IncreasingEvent E) (hf : IncreasingEvent F) (hg : IncreasingEvent G) :
    (bondLaw PlaneSite p).real E * ((bondLaw PlaneSite p).real F*(bondLaw PlaneSite p).real G) ≤
      (bondLaw PlaneSite p).real (E∩(F∩G)) := by
  have hfg := association_bondLaw_increasing p S F G hF hG hf hg
  have hfgi : IncreasingEvent (F∩G) :=
    fun _ _ h hx => ⟨hf h hx.1,hg h hx.2⟩
  exact (mul_le_mul_of_nonneg_left hfg measureReal_nonneg).trans
    (association_bondLaw_increasing p S E (F∩G) hE (hF.inter hG) he hfgi)

private theorem association_three_decreasing (p : unitInterval) (S : Finset (PlaneSite×Bool))
    (E F G : Set (BondField PlaneSite)) (hE : ReadsOnly E S) (hF : ReadsOnly F S) (hG : ReadsOnly G S)
    (he : DecreasingEvent E) (hf : DecreasingEvent F) (hg : DecreasingEvent G) :
    (bondLaw PlaneSite p).real E * ((bondLaw PlaneSite p).real F*(bondLaw PlaneSite p).real G) ≤
      (bondLaw PlaneSite p).real (E∩(F∩G)) := by
  have hfg := association_bondLaw_decreasing p S F G hF hG hf hg
  have hfgi : DecreasingEvent (F∩G) :=
    fun _ _ h hx => ⟨hf h hx.1,hg h hx.2⟩
  exact (mul_le_mul_of_nonneg_left hfg measureReal_nonneg).trans
    (association_bondLaw_decreasing p S E (F∩G) hE (hF.inter hG) he hfgi)

/-- Rounding widths preserves the comparisons needed for C3 and C4. -/
def roundedWidth (w : ℕ) : ℕ := 2*((w+1)/2)
def stripOffset (w : ℕ) : ℕ := 2*(w/8)

theorem rounded_width_bounds (w : ℕ) (hw : 4 ≤ w) :
    w ≤ roundedWidth w ∧ 2*roundedWidth w+2*stripOffset w ≤ 3*w := by
  unfold roundedWidth stripOffset
  omega

theorem rounded_width_even (w : ℕ) : Even (roundedWidth w:ℤ) := by
  refine ⟨((w+1)/2:ℕ),?_⟩
  unfold roundedWidth
  push_cast
  ring

theorem strip_offset_even (w : ℕ) : Even (stripOffset w:ℤ) := by
  refine ⟨(w/8:ℕ),?_⟩
  unfold stripOffset
  push_cast
  ring

/-- Long-test probability, explicit from the X10 lower bounds. The exponent
is the sum of the two stacked vertical exponents and the bridge exponent. -/
theorem longTest_probability_lower (p : unitInterval) {w W a m : ℤ} {L : ℕ}
    (hw : 0 ≤ w) (hW : w ≤ W) (ha : 0 ≤ a) (hwidth : 2*W+2*a ≤ 3*w)
    (hm : 0 ≤ m) (hmEven : Even m) (hWEven : Even W) (haEven : Even a)
    (hL : 2 < L) {c : ℝ} (hc : 0 ≤ c)
    (hV : c ≤ verticalProb p 0 w 0 (3*m))
    (hH : c ≤ horizontalProb p 0 (3*w) 0 m true) :
    c^(2*(3*(L-1)+1)+1) ≤ (bondLaw PlaneSite p).real {ω | LongTest ω a W m L} := by
  have hW₀ : 0 ≤ W := hw.trans hW
  have hWV := hV.trans (verticalProb_widen p hW)
  have hWH := hH.trans (horizontalProb_narrow p hW₀ (by omega : W ≤ 3*w))
  have hTall := verticalProb_stack p W m hm hmEven hWEven (L-1) hc hWV hWH
  have hTall' : c^(3*(L-1)+1) ≤ verticalProb p 0 W 0 (((L:ℤ)+2)*m) := by
    have hcast : (((L-1:ℕ):ℤ)+3) = (L:ℤ)+2 := by omega
    rwa [hcast] at hTall
  have hEvenBottom : Even (-(L:ℤ)*m) := hmEven.mul_left (-(L:ℤ))
  have hleftTr := verticalProb_translate p (-a-W) (-(L:ℤ)*m) W (((L:ℤ)+2)*m)
    ((haEven.neg.sub hWEven).add hEvenBottom)
  have hrightTr := verticalProb_translate p a (-(L:ℤ)*m) W (((L:ℤ)+2)*m)
    (haEven.add hEvenBottom)
  rw [sub_add_cancel,show -(L:ℤ)*m+((L:ℤ)+2)*m = 2*m by ring] at hleftTr
  rw [show -(L:ℤ)*m+((L:ℤ)+2)*m = 2*m by ring] at hrightTr
  have hBridge := hH.trans (horizontalProb_narrow p (by omega : 0 ≤ 2*W+2*a) hwidth)
  have hBridgeTr := horizontalProb_translate p (-a-W) m (2*W+2*a) m true
    ((haEven.neg.sub hWEven).add hmEven)
  rw [show -a-W+(2*W+2*a) = a+W by ring,show m+m = 2*m by ring] at hBridgeTr
  let E : Set (BondField PlaneSite) := {ω | VerticalCross ω (-a-W) (-a) (-(L:ℤ)*m) (2*m)}
  let F : Set (BondField PlaneSite) := {ω | VerticalCross ω a (a+W) (-(L:ℤ)*m) (2*m)}
  let G : Set (BondField PlaneSite) := {ω | HorizontalCross ω (-a-W) (a+W) m (2*m) true}
  let S := longSupport a W m L
  have hE : ReadsOnly E S := (vertical_readsOnly _ _ _ _).mono
    (fun z hz => Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hF : ReadsOnly F S := (vertical_readsOnly _ _ _ _).mono
    (fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have hG : ReadsOnly G S := (horizontal_readsOnly _ _ _ _ _).mono
    (fun z hz => Finset.mem_union_right _ hz)
  have hEprob : c^(3*(L-1)+1) ≤ (bondLaw PlaneSite p).real E := hTall'.trans_eq hleftTr.symm
  have hFprob : c^(3*(L-1)+1) ≤ (bondLaw PlaneSite p).real F := hTall'.trans_eq hrightTr.symm
  have hGprob : c ≤ (bondLaw PlaneSite p).real G := hBridge.trans_eq hBridgeTr.symm
  have hassoc := association_three_increasing p S E F G hE hF hG
    (vertical_increasing _ _ _ _) (vertical_increasing _ _ _ _) (horizontal_increasing _ _ _ _ _)
  change _ ≤ (bondLaw PlaneSite p).real (E∩(F∩G))
  apply le_trans _ hassoc
  rw [show 2*(3*(L-1)+1)+1 = (3*(L-1)+1)+(3*(L-1)+1)+1 by omega,pow_add,pow_add,pow_one,mul_assoc]
  have hmul := mul_le_mul hFprob hGprob hc measureReal_nonneg
  exact mul_le_mul hEprob hmul (mul_nonneg (pow_nonneg hc _) hc) measureReal_nonneg

/-- Short-test probability from X10's vertical upper bound and X12's
horizontal upper bound for the fixed aspect ratio L+2. -/
theorem shortTest_probability_lower (p : unitInterval) {w W a m : ℤ} {L : ℕ}
    (hw : 0 ≤ w) (hW : w ≤ W) (_ha : 0 ≤ a) (hwidth : 2*W+2*a ≤ 3*w)
    (_hm : 0 ≤ m) (hmEven : Even m) (hWEven : Even W) (haEven : Even a)
    {c cL : ℝ} (_hc : 0 ≤ c) (hcL : 0 ≤ cL)
    (hV : verticalProb p 0 (3*w) 0 m ≤ 1-c)
    (hH : horizontalProb p 0 w 0 (((L:ℤ)+2)*m) true ≤ 1-cL) :
    c*cL^2 ≤ (bondLaw PlaneSite p).real {ω | ShortTest ω a W m L} := by
  have hEvenBottom : Even (-2*m) := hmEven.mul_left (-2)
  have hVTr := verticalProb_translate p (-a-W) (-2*m) (2*W+2*a) m
    ((haEven.neg.sub hWEven).add hEvenBottom)
  rw [show -a-W+(2*W+2*a) = a+W by ring,show -2*m+m = -m by ring] at hVTr
  have hVupper := (verticalProb_widen p hwidth).trans hV
  have hHleft := horizontalProb_translate p (-a-W) (-2*m) W (((L:ℤ)+2)*m) true
    ((haEven.neg.sub hWEven).add hEvenBottom)
  have hHright := horizontalProb_translate p a (-2*m) W (((L:ℤ)+2)*m) false
    (haEven.add hEvenBottom)
  rw [sub_add_cancel,show -2*m+((L:ℤ)+2)*m = L*m by ring] at hHleft
  rw [show -2*m+((L:ℤ)+2)*m = L*m by ring,horizontalProb_reverse p W _ hWEven] at hHright
  have hHupper := (horizontalProb_narrow p hw hW).trans hH
  let E : Set (BondField PlaneSite) := {ω | VerticalCross ω (-a-W) (a+W) (-2*m) (-m)}
  let F : Set (BondField PlaneSite) := {ω | HorizontalCross ω (-a-W) (-a) (-2*m) (L*m) true}
  let G : Set (BondField PlaneSite) := {ω | HorizontalCross ω a (a+W) (-2*m) (L*m) false}
  let S := shortSupport a W m L
  have hE : ReadsOnly E S := (vertical_readsOnly _ _ _ _).mono
    (fun z hz => Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  have hF : ReadsOnly F S := (horizontal_readsOnly _ _ _ _ _).mono
    (fun z hz => Finset.mem_union_left _ (Finset.mem_union_right _ hz))
  have hG : ReadsOnly G S := (horizontal_readsOnly _ _ _ _ _).mono
    (fun z hz => Finset.mem_union_right _ hz)
  have hEp : (bondLaw PlaneSite p).real E ≤ 1-c := hVTr.trans_le hVupper
  have hFp : (bondLaw PlaneSite p).real F ≤ 1-cL := hHleft.trans_le hHupper
  have hGp : (bondLaw PlaneSite p).real G ≤ 1-cL := hHright.trans_le hHupper
  have hEprob : c ≤ (bondLaw PlaneSite p).real Eᶜ := by
    rw [probReal_compl_eq_one_sub (finiteSupport_measurable S hE)]
    linarith
  have hFprob : cL ≤ (bondLaw PlaneSite p).real Fᶜ := by
    rw [probReal_compl_eq_one_sub (finiteSupport_measurable S hF)]
    linarith
  have hGprob : cL ≤ (bondLaw PlaneSite p).real Gᶜ := by
    rw [probReal_compl_eq_one_sub (finiteSupport_measurable S hG)]
    linarith
  have hEd : DecreasingEvent Eᶜ :=
    fun a b h hb ha => hb (vertical_increasing _ _ _ _ h ha)
  have hFd : DecreasingEvent Fᶜ :=
    fun a b h hb ha => hb (horizontal_increasing _ _ _ _ _ h ha)
  have hGd : DecreasingEvent Gᶜ :=
    fun a b h hb ha => hb (horizontal_increasing _ _ _ _ _ h ha)
  have hassoc := association_three_decreasing p S Eᶜ Fᶜ Gᶜ hE.compl hF.compl hG.compl hEd hFd hGd
  change _ ≤ (bondLaw PlaneSite p).real (Eᶜ∩(Fᶜ∩Gᶜ))
  apply le_trans _ hassoc
  rw [pow_two]
  exact mul_le_mul hEprob (mul_le_mul hFprob hGprob hcL measureReal_nonneg)
    (mul_nonneg hcL hcL) measureReal_nonneg

end
end FiniteRange.Games.Counterexample
