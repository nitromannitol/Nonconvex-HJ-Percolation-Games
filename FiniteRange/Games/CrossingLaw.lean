import FiniteRange.Games.EventGeometry

/-! C3–C4: translation and reflection of the actual Bernoulli bond law
and of the oriented rectangle crossing events. -/

open MeasureTheory ProbabilityTheory

namespace FiniteRange.Games.Counterexample

noncomputable section

def shiftBond (z : PlaneSite) (ω : BondField PlaneSite) : BondField PlaneSite :=
  fun x i => ω (x+z) i

theorem shiftBond_measurable (z : PlaneSite) : Measurable (shiftBond z) :=
  measurable_pi_iff.mpr (fun x => measurable_pi_apply (x+z))

theorem shiftBond_law (p : unitInterval) (z : PlaneSite) :
    (bondLaw PlaneSite p).map (shiftBond z) = bondLaw PlaneSite p := by
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : PlaneSite => bondPairLaw p) (f := fun x => x+z) (fun _ _ h => add_right_cancel h)

theorem height_neg (z : PlaneSite) : height (-z) = -height z := by rcases z with ⟨a,b⟩; simp [height]; ring
theorem transverse_neg (z : PlaneSite) : transverse (-z) = -transverse z := by rcases z with ⟨a,b⟩; simp [transverse]; ring

def UpPath.shift {lo hi : ℤ} (P : UpPath lo hi) (z : PlaneSite) :
    UpPath (lo+height z) (hi+height z) where
  pos t := P.pos (t-height z)+z
  height_eq t ht ht' := by rw [height_add,P.height_eq _ (by omega) (by omega)]; omega
  step t ht ht' := by
    obtain ⟨i,hi⟩ := P.step (t-height z) (by omega) (by omega)
    refine ⟨i,?_⟩
    rw [show t+1-height z = (t-height z)+1 by omega, hi]
    abel

theorem UpPath.shift_open {lo hi : ℤ} {P : UpPath lo hi}
    {ω : BondField PlaneSite} (z : PlaneSite) (hP : P.IsOpen (shiftBond z ω)) :
    (P.shift z).IsOpen ω := by
  intro t ht ht'
  obtain ⟨i,hi,hopen⟩ := hP (t-height z) (by omega) (by omega)
  refine ⟨i,?_,?_⟩
  · change P.pos (t+1-height z)+z = P.pos (t-height z)+z+upward i
    rw [show t+1-height z = (t-height z)+1 by omega, hi]
    abel
  · change ω (P.pos (t+1-height z)+z) i = true
    rw [show t+1-height z = (t-height z)+1 by omega]
    exact hopen

theorem UpPath.shift_inStrip {lo hi left right : ℤ} {P : UpPath lo hi}
    (z : PlaneSite) (hP : P.InStrip left right) :
    (P.shift z).InStrip (left+transverse z) (right+transverse z) := by
  intro t ht ht'
  change left+transverse z ≤ transverse (P.pos (t-height z)+z) ∧
    transverse (P.pos (t-height z)+z) ≤ right+transverse z
  rw [transverse_add]
  obtain ⟨h₁,h₂⟩ := hP (t-height z) (by omega) (by omega)
  exact ⟨by omega,by omega⟩

theorem vertical_shift_forward {ω : BondField PlaneSite} (z : PlaneSite)
    {left right bottom top : ℤ} (h : VerticalCross (shiftBond z ω) left right bottom top) :
    VerticalCross ω (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) := by
  obtain ⟨P,hP,hstrip⟩ := h
  exact ⟨P.shift z,P.shift_open z hP,P.shift_inStrip z hstrip⟩

theorem vertical_shift_iff (ω : BondField PlaneSite) (z : PlaneSite) (left right bottom top : ℤ) :
    VerticalCross (shiftBond z ω) left right bottom top ↔
      VerticalCross ω (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) := by
  constructor
  · exact vertical_shift_forward z
  · intro h
    have hf : shiftBond (-z) (shiftBond z ω) = ω := by
      funext x i
      simp [shiftBond,add_assoc]
    have h' : VerticalCross (shiftBond (-z) (shiftBond z ω)) (left+transverse z)
        (right+transverse z) (bottom+height z) (top+height z) := hf.symm ▸ h
    have he := vertical_shift_forward (-z) h'
    simpa only [height_neg,transverse_neg,add_neg_cancel_right] using he

theorem horizontal_shift_forward {ω : BondField PlaneSite} (z : PlaneSite)
    {left right bottom top : ℤ} {dir : Bool}
    (h : HorizontalCross (shiftBond z ω) left right bottom top dir) :
    HorizontalCross ω (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) dir := by
  obtain ⟨s,t,hs,hst,ht,P,hP,hstrip,hends⟩ := h
  refine ⟨s+height z,t+height z,by omega,by omega,by omega,P.shift z,P.shift_open z hP,
    P.shift_inStrip z hstrip,?_⟩
  cases dir <;>
    simp only [Bool.false_eq_true,if_false,if_true,UpPath.shift,add_sub_cancel_right,transverse_add] at hends ⊢ <;>
    exact ⟨by omega,by omega⟩

theorem horizontal_shift_iff (ω : BondField PlaneSite) (z : PlaneSite)
    (left right bottom top : ℤ) (dir : Bool) :
    HorizontalCross (shiftBond z ω) left right bottom top dir ↔
      HorizontalCross ω (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) dir := by
  constructor
  · exact horizontal_shift_forward z
  · intro h
    have hf : shiftBond (-z) (shiftBond z ω) = ω := by
      funext x i
      simp [shiftBond,add_assoc]
    have h' : HorizontalCross (shiftBond (-z) (shiftBond z ω)) (left+transverse z)
        (right+transverse z) (bottom+height z) (top+height z) dir := hf.symm ▸ h
    have he := horizontal_shift_forward (-z) h'
    simpa only [height_neg,transverse_neg,add_neg_cancel_right] using he

def flipSite (z : PlaneSite) : PlaneSite := (z.2,z.1)

theorem flipSite_involutive (z : PlaneSite) : flipSite (flipSite z) = z := by cases z; rfl
theorem flipSite_injective : Function.Injective flipSite := fun _ _ h => by
  have he := congrArg flipSite h
  simpa only [flipSite_involutive] using he

theorem height_flip (z : PlaneSite) : height (flipSite z) = height z := by simp [height,flipSite,add_comm]
theorem transverse_flip (z : PlaneSite) : transverse (flipSite z) = -transverse z := by simp [transverse,flipSite]
theorem flipSite_add (z w : PlaneSite) : flipSite (z+w) = flipSite z+flipSite w := rfl
theorem flipSite_upward (i : Bool) : flipSite (upward i) = upward (!i) := by cases i <;> rfl

def flipBond (ω : BondField PlaneSite) : BondField PlaneSite :=
  fun x i => ω (flipSite x) (!i)

theorem flipBond_measurable : Measurable flipBond :=
  measurable_pi_iff.mpr (fun x => measurable_pi_iff.mpr (fun i =>
    (measurable_pi_apply (!i)).comp (measurable_pi_apply (flipSite x))))

theorem flipBond_law (p : unitInterval) : (bondLaw PlaneSite p).map flipBond = bondLaw PlaneSite p := by
  let fs : BondField PlaneSite → BondField PlaneSite := fun ω x => ω (flipSite x)
  let fb : BondField PlaneSite → BondField PlaneSite := fun ω x i => ω x (!i)
  have hfs : Measurable fs := measurable_pi_iff.mpr (fun x => measurable_pi_apply (flipSite x))
  have hfb : Measurable fb :=
    measurable_pi_iff.mpr (fun x => measurable_pi_iff.mpr (fun i =>
      (measurable_pi_apply (!i)).comp (measurable_pi_apply x)))
  have hs : (bondLaw PlaneSite p).map fs = bondLaw PlaneSite p :=
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : PlaneSite => bondPairLaw p) flipSite_injective
  have hb : (bondPairLaw p).map (fun w i => w (!i)) = bondPairLaw p :=
    Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Bool => bernoulliMeasure true false p) (fun a b h => by cases a <;> cases b <;> simp_all)
  have hbb : (bondLaw PlaneSite p).map fb = bondLaw PlaneSite p := by
    unfold bondLaw
    change (Measure.infinitePi (fun _ : PlaneSite => bondPairLaw p)).map
      (fun w x => (fun w i => w (!i)) (w x)) = _
    rw [Measure.infinitePi_map_pi _ (fun _ => measurable_pi_iff.mpr (fun i => measurable_pi_apply (!i)))]
    simp only [hb]
  rw [show flipBond = fb ∘ fs from rfl, ← Measure.map_map hfb hfs,hs,hbb]

def UpPath.flip {lo hi : ℤ} (P : UpPath lo hi) : UpPath lo hi where
  pos t := flipSite (P.pos t)
  height_eq t ht ht' := by rw [height_flip,P.height_eq t ht ht']
  step t ht ht' := by
    obtain ⟨i,hi⟩ := P.step t ht ht'
    exact ⟨!i,by rw [hi,flipSite_add,flipSite_upward]⟩

theorem UpPath.flip_open {lo hi : ℤ} {P : UpPath lo hi} {ω : BondField PlaneSite}
    (hP : P.IsOpen (flipBond ω)) : P.flip.IsOpen ω := by
  intro t ht ht'
  obtain ⟨i,hi,hopen⟩ := hP t ht ht'
  exact ⟨!i,by change flipSite (P.pos (t+1)) = _; rw [hi,flipSite_add,flipSite_upward,UpPath.flip], hopen⟩

theorem UpPath.flip_inStrip {lo hi left right : ℤ} {P : UpPath lo hi} (hP : P.InStrip left right) :
    P.flip.InStrip (-right) (-left) := by
  intro t ht ht'
  change -right ≤ transverse (flipSite (P.pos t)) ∧ transverse (flipSite (P.pos t)) ≤ -left
  rw [transverse_flip]
  have h := hP t ht ht'
  omega

theorem horizontal_flip_forward {ω : BondField PlaneSite} {left right bottom top : ℤ} {dir : Bool}
    (h : HorizontalCross (flipBond ω) left right bottom top dir) :
    HorizontalCross ω (-right) (-left) bottom top (!dir) := by
  obtain ⟨s,t,hs,hst,ht,P,hP,hstrip,hends⟩ := h
  refine ⟨s,t,hs,hst,ht,P.flip,P.flip_open hP,P.flip_inStrip hstrip,?_⟩
  cases dir <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,
    UpPath.flip,transverse_flip] at hends ⊢ <;> exact ⟨by omega,by omega⟩

theorem horizontal_flip_iff (ω : BondField PlaneSite) (left right bottom top : ℤ) (dir : Bool) :
    HorizontalCross (flipBond ω) left right bottom top dir ↔
      HorizontalCross ω (-right) (-left) bottom top (!dir) := by
  constructor
  · exact horizontal_flip_forward
  · intro h
    have hf : flipBond (flipBond ω) = ω := by
      funext x i
      simp [flipBond,flipSite_involutive]
    have h' : HorizontalCross (flipBond (flipBond ω)) (-right) (-left) bottom top (!dir) := hf.symm ▸ h
    simpa only [neg_neg,Bool.not_not] using horizontal_flip_forward h'

def verticalProb (p : unitInterval) (left right bottom top : ℤ) : ℝ :=
  (bondLaw PlaneSite p).real {ω | VerticalCross ω left right bottom top}

def horizontalProb (p : unitInterval) (left right bottom top : ℤ) (dir : Bool) : ℝ :=
  (bondLaw PlaneSite p).real {ω | HorizontalCross ω left right bottom top dir}

theorem verticalProb_shift (p : unitInterval) (z : PlaneSite) (left right bottom top : ℤ) :
    verticalProb p (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) =
      verticalProb p left right bottom top := by
  unfold verticalProb
  rw [measureReal_def,measureReal_def]
  rw [← show shiftBond z ⁻¹' {ω | VerticalCross ω left right bottom top} =
      {ω | VerticalCross ω (left+transverse z) (right+transverse z) (bottom+height z) (top+height z)}
    from Set.ext (fun ω => vertical_shift_iff ω z left right bottom top),
    ← Measure.map_apply (shiftBond_measurable z) (vertical_measurable left right bottom top),
    shiftBond_law]

theorem horizontalProb_shift (p : unitInterval) (z : PlaneSite)
    (left right bottom top : ℤ) (dir : Bool) :
    horizontalProb p (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) dir =
      horizontalProb p left right bottom top dir := by
  unfold horizontalProb
  rw [measureReal_def,measureReal_def]
  rw [← show shiftBond z ⁻¹' {ω | HorizontalCross ω left right bottom top dir} =
      {ω | HorizontalCross ω (left+transverse z) (right+transverse z) (bottom+height z) (top+height z) dir}
    from Set.ext (fun ω => horizontal_shift_iff ω z left right bottom top dir),
    ← Measure.map_apply (shiftBond_measurable z) (horizontal_measurable left right bottom top dir),
    shiftBond_law]

theorem horizontalProb_flip (p : unitInterval) (left right bottom top : ℤ) (dir : Bool) :
    horizontalProb p (-right) (-left) bottom top (!dir) =
      horizontalProb p left right bottom top dir := by
  unfold horizontalProb
  rw [measureReal_def,measureReal_def]
  rw [← show flipBond ⁻¹' {ω | HorizontalCross ω left right bottom top dir} =
      {ω | HorizontalCross ω (-right) (-left) bottom top (!dir)}
    from Set.ext (fun ω => horizontal_flip_iff ω left right bottom top dir),
    ← Measure.map_apply flipBond_measurable (horizontal_measurable left right bottom top dir),flipBond_law]

/-- Given a parity-compatible (transverse,height) shift, find its two
integer basis coordinates. -/
def parityShift (a b : ℤ) : PlaneSite := ((a+b)/2,(b-a)/2)

theorem parityShift_coordinates (a b : ℤ) (h : Even (a+b)) :
    transverse (parityShift a b) = a ∧ height (parityShift a b) = b := by
  obtain ⟨k,hk⟩ := h
  unfold transverse height parityShift
  dsimp
  omega

end
end FiniteRange.Games.Counterexample
